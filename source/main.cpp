// WaveSketch: draw one cycle of a wave, hear it as a tone.
#ifndef UNICODE
#define UNICODE
#endif
#define _WIN32_WINNT 0x0A00
#define NOMINMAX
#include <windows.h>
#include <windowsx.h>
#include <mmdeviceapi.h>
#include <audioclient.h>
#include <avrt.h>
#include <dwmapi.h>
#include <commdlg.h>
#include <shellapi.h>
#include <objidl.h>
#include <algorithm>
using std::min; using std::max;
#include <gdiplus.h>
#include <atomic>
#include <cwchar>
#include <string>
#include <vector>
#include "synth.h"
using namespace Gdiplus;

// ---------- shared state ----------
typedef std::vector<float> Wave;
static HWND hwnd;

// Layers: each is its own wave. The sound is always all of them added together.
struct Layer {
    Wave w = Wave(WAVE_N, 0.f);
    int id = 0;                               // gives the layer its number and color
    double level = 1;                         // how much it adds to the mix, 0..1
    bool on = true;                           // off: kept, but left out of the mix
    int repeat = 1;                           // how many times it fits across the main wave
    bool operator==(const Layer& o) const { return id == o.id && on == o.on && level == o.level && repeat == o.repeat && w == o.w; }
};
struct Doc { std::vector<Layer> layers; int active; double gain; MixMode mode; };
static const int MAX_LAYERS = 8, MAX_REPEAT = 16;
static std::vector<Layer> layers(1);
static int active = 0;
static bool picked = true;                    // false: no layer selected, just looking at the whole
static MixMode mixMode = ADD;
static double mixGain = 1;                    // height of the combined wave; Fit sets it
static double mixPeak = 0;                    // height the layers add up to before that
static Wave wave(WAVE_N, 0.f);                // the selected layer's line, as it is being edited
static Wave master(WAVE_N, 0.f);              // all layers added up, turned down to fit if need be
static std::vector<Doc> undoList, redoList;

static CRITICAL_SECTION lock;                 // guards bank; only ever held for a moment
static Synth::Bank bank;
static std::atomic<bool> playing{false};
static std::atomic<double> gTargetFreq{220}, gTargetGain{0.16};

// Piano keys: one octave, C to C.
static const int KEYS = Mixer::KEYS;
static std::atomic<bool> pianoOpen{false};
static std::atomic<unsigned> keysHeld{0};     // one bit per key
static std::atomic<double> keyFreq[KEYS];     // fixed when the key goes down
static std::atomic<unsigned> keyPresses[KEYS];
static std::atomic<bool> struck{false};       // false: Horn, true: Piano
static const double SUSTAIN[] = {0.25, 0.5, 1, 1.5, 2, 3, 4, 6, 8, 12};   // seconds to fade away
static const int SUSTAINS = sizeof SUSTAIN / sizeof *SUSTAIN;
static std::atomic<int> sustain{5};
static HANDLE audioThread;
static bool audioRunning = false;               // guarded by lock
static const UINT WM_AUDIO_FAILED = WM_APP + 1;

static const double VOLUME_DEFAULT = 0.5, NOTE_DEFAULT = 57;   // MIDI note number, 57 = A3 = 220 Hz
static const double NOTE_LO = 12, NOTE_HI = 120;               // C0 (16 Hz) to C9 (8372 Hz)
static double volume = VOLUME_DEFAULT, note = NOTE_DEFAULT;
static std::wstring problem;

static double noteFreq(double n) { return 440 * pow(2, (n - 69) / 12); }
static void pushParams() { gTargetFreq = noteFreq(note); gTargetGain = volume * volume; }

// ---------- audio ----------
static void audioFailed() {
    EnterCriticalSection(&lock);
    audioRunning = false;
    playing = false;
    LeaveCriticalSection(&lock);
    PostMessageW(hwnd, WM_AUDIO_FAILED, 0, 0);
}
enum Outcome { FINISHED, DEVICE_LOST, NO_DEVICE };

// Plays through WASAPI, Windows' native sound path, at the device's own format.
// Windows wakes us every ~10 ms; we keep 100 ms queued so a late wake-up is never
// heard. With the piano open we queue less, so keys respond quickly, but add more
// as soon as the queue gets close to running dry.
static Outcome runDevice(Mixer& mixer) {
    IMMDeviceEnumerator* en = nullptr; IMMDevice* dev = nullptr;
    IAudioClient* client = nullptr; IAudioRenderClient* out = nullptr;
    WAVEFORMATEX* f = nullptr;
    HANDLE ev = CreateEventW(nullptr, FALSE, FALSE, nullptr);
    Outcome result = NO_DEVICE;
    WAVEFORMATEX own = {WAVE_FORMAT_IEEE_FLOAT, 2, 48000, 48000 * 8, 8, 32, 0};
    UINT32 size = 0;
    auto open = [&]() -> bool {
        if (FAILED(CoCreateInstance(__uuidof(MMDeviceEnumerator), nullptr, CLSCTX_ALL, __uuidof(IMMDeviceEnumerator), (void**)&en))) return false;
        if (FAILED(en->GetDefaultAudioEndpoint(eRender, eConsole, &dev))) return false;
        if (FAILED(dev->Activate(__uuidof(IAudioClient), CLSCTX_ALL, nullptr, (void**)&client))) return false;
        if (FAILED(client->GetMixFormat(&f))) return false;
        bool isFloat = f->wFormatTag == WAVE_FORMAT_IEEE_FLOAT;
        if (f->wFormatTag == WAVE_FORMAT_EXTENSIBLE)
            isFloat = ((WAVEFORMATEXTENSIBLE*)f)->SubFormat.Data1 == WAVE_FORMAT_IEEE_FLOAT;
        isFloat = isFloat && f->wBitsPerSample == 32;
        DWORD flags = AUDCLNT_STREAMFLAGS_EVENTCALLBACK;
        if (!isFloat) flags |= AUDCLNT_STREAMFLAGS_AUTOCONVERTPCM | AUDCLNT_STREAMFLAGS_SRC_DEFAULT_QUALITY;
        else own = {f->wFormatTag, f->nChannels, f->nSamplesPerSec, f->nAvgBytesPerSec, f->nBlockAlign, 32, 0};
        if (FAILED(client->Initialize(AUDCLNT_SHAREMODE_SHARED, flags, 3000000, 0, isFloat ? f : &own, nullptr))) return false;
        return SUCCEEDED(client->GetBufferSize(&size)) && SUCCEEDED(client->SetEventHandle(ev)) &&
               SUCCEEDED(client->GetService(__uuidof(IAudioRenderClient), (void**)&out));
    };
    if (open()) {
        mixer.setRate(own.nSamplesPerSec);
        const int ch = own.nChannels, rate = own.nSamplesPerSec;
        std::vector<float> mono(size);
        static UINT32 steadyMs = 100, pianoMs = 40;
        UINT32 quiet = 0;
        bool started = false;
        result = DEVICE_LOST;
        for (;;) {
            UINT32 queued = 0;
            if (started && WaitForSingleObject(ev, 2000) != WAIT_OBJECT_0) break;
            if (FAILED(client->GetCurrentPadding(&queued))) break;
            UINT32& ms = pianoOpen ? pianoMs : steadyMs;
            if (started && queued < (UINT32)rate * 5 / 1000) ms = min(200u, ms + 20);
            const UINT32 target = min(size, rate * ms / 1000);
            if (queued < target) {
                const UINT32 n = target - queued;
                EnterCriticalSection(&lock);
                const bool on = playing;
                const Synth::Bank want = bank;
                const unsigned held = keysHeld;
                const bool wanted = on || held || pianoOpen;
                if (!wanted && !mixer.sounding() && quiet > target) audioRunning = false;
                const bool done = !audioRunning;
                LeaveCriticalSection(&lock);
                if (done) { result = FINISHED; break; }
                BYTE* p;
                if (FAILED(out->GetBuffer(n, &p))) break;
                Mixer::Controls c;
                c.bank = want;
                c.toneFreq = gTargetFreq;
                c.toneGain = on ? gTargetGain.load() : 0;
                c.keyGain = pianoOpen ? gTargetGain.load() : 0;
                c.held = held;
                c.struck = struck;
                c.sustain = SUSTAIN[sustain];
                for (int k = 0; k < KEYS; k++) { c.presses[k] = keyPresses[k]; c.keyFreq[k] = keyFreq[k]; }
                mixer.render(mono.data(), n, c);
                float* o = (float*)p;
                for (UINT32 i = 0; i < n; i++)
                    for (int c = 0; c < ch; c++) *o++ = c < 2 ? mono[i] : 0;
                if (FAILED(out->ReleaseBuffer(n, 0))) break;
                quiet = wanted || mixer.sounding() ? 0 : quiet + n;
            }
            if (!started) { if (FAILED(client->Start())) break; started = true; }
        }
        client->Stop();
    }
    if (out) out->Release();
    if (client) client->Release();
    if (dev) dev->Release();
    if (en) en->Release();
    if (f) CoTaskMemFree(f);
    CloseHandle(ev);
    return result;
}
static DWORD WINAPI audioMain(void*) {
    CoInitializeEx(nullptr, COINIT_MULTITHREADED);
    DWORD task = 0;
    HANDLE boost = AvSetMmThreadCharacteristicsW(L"Pro Audio", &task);
    {
        Mixer mixer;
        Outcome r = NO_DEVICE;
        // If headphones are plugged in or out mid-tone, move to the new output.
        for (int tries = 0; tries < 5; tries++) {
            r = runDevice(mixer);
            if (r != DEVICE_LOST) break;
            mixer.reset();
            Sleep(200);
        }
        if (r != FINISHED) audioFailed();
    }
    if (boost) AvRevertMmThreadCharacteristics(boost);
    CoUninitialize();
    return 0;
}

static void stopTone() { playing = false; }
static void joinAudio() {
    if (audioThread) WaitForSingleObject(audioThread, 3000);
}
static void ensureAudio() {
    problem.clear();
    pushParams();
    EnterCriticalSection(&lock);
    const bool resume = audioRunning;         // already running, or still fading out
    audioRunning = true;
    LeaveCriticalSection(&lock);
    if (resume) return;
    if (audioThread) CloseHandle(audioThread);
    audioThread = CreateThread(nullptr, 0, audioMain, nullptr, 0, nullptr);
    if (!audioThread) audioFailed();
}
static void startTone() {
    if (playing || bank->silent) return;
    playing = true;
    ensureAudio();
}

// ---------- editing ----------
static bool isBlank(const Wave& w) { return std::all_of(w.begin(), w.end(), [](float v) { return v == 0; }); }
static bool blank() { return isBlank(wave); }         // the selected layer
static bool allBlank() {
    for (int k = 0; k < (int)layers.size(); k++) if (!isBlank(k == active ? wave : layers[k].w)) return false;
    return true;
}
static void waveChanged() {
    layers[active].w = wave;
    // Multiply and Bend use the first drawn layer that's on as the sound to change.
    std::vector<Part> parts;
    for (const Layer& l : layers)
        if (l.on && !isBlank(l.w) && (l.level > 0 || (mixMode != ADD && parts.empty()))) parts.push_back({l.w.data(), l.level, l.repeat});
    const MixMode mode = parts.size() < 2 ? ADD : mixMode;
    for (int i = 0; i < WAVE_N; i++) master[i] = (float)combineAt(parts, mode, (double)i / WAVE_N);
    Spectrum mix = combine(parts, mode);
    for (auto& h : mix) h *= mixGain;
    mixPeak = 0;
    for (float v : master) mixPeak = max(mixPeak, (double)fabsf(v));
    const double fit = min(mixGain, mixPeak > 0 ? 1 / mixPeak : mixGain);   // never taller than the paper
    for (float& v : master) v = (float)(v * fit);
    auto fresh = std::make_shared<WaveBank>();
    fresh->build(mix);
    Synth::Bank next = fresh;
    EnterCriticalSection(&lock);
    bank.swap(next);
    LeaveCriticalSection(&lock);
}
static Doc now() {
    Doc d = {layers, active, mixGain, mixMode};
    d.layers[active].w = wave;
    return d;
}
static void rememberDoc(const Doc& before) {
    if (before.layers == now().layers && before.gain == mixGain) return;
    undoList.push_back(before);
    if (undoList.size() > 100) undoList.erase(undoList.begin());
    redoList.clear();
}
static void remember(const Wave& before) {            // when only the selected layer's line changed
    if (before == wave) return;
    Doc d = {layers, active, mixGain, mixMode};
    d.layers[active].w = before;
    rememberDoc(d);
}
static void showDoc(const Doc& d) {
    layers = d.layers;
    active = d.active;
    mixGain = d.gain;
    if (layers.size() == 1) picked = true;
    wave = layers[active].w;
    waveChanged();
}
static const double FULL = 0.8;                       // the height of the starter shapes
static double fitGain() { return mixPeak > 0.002 ? std::clamp(FULL / mixPeak, 0.05, 20.0) : mixGain; }
static void refit() {                                 // keeps a fitted mix fitted when the mode changes
    if (mixGain == 1) return;
    mixGain = fitGain();
    waveChanged();
}
static void setMode(MixMode m) {
    if (m == mixMode) return;
    mixMode = m;
    waveChanged();
    refit();
}
static void step(std::vector<Doc>& from, std::vector<Doc>& to) {
    if (from.empty()) return;
    to.push_back(now());
    const Doc d = from.back();
    from.pop_back();
    showDoc(d);
    if (d.mode != mixMode) refit();
}
static void selectLayer(int k) {
    layers[active].w = wave;
    active = std::clamp(k, 0, (int)layers.size() - 1);
    wave = layers[active].w;
    picked = true;
}
static void deselect() { if (layers.size() > 1) picked = false; }   // a lone layer stays selected
static void addLayer() {
    const Doc before = now();
    Layer l;
    while (std::any_of(layers.begin(), layers.end(), [&](const Layer& o) { return o.id == l.id; })) l.id++;
    layers.push_back(l);
    selectLayer((int)layers.size() - 1);
    rememberDoc(before);
    waveChanged();
}
static void removeLayer() {
    const Doc before = now();
    layers.erase(layers.begin() + active);
    active = min(active, (int)layers.size() - 1);
    wave = layers[active].w;
    if (layers.size() == 1) picked = true;
    if (layers.size() == 1) mixGain = 1;          // a lone layer sounds just as it's drawn
    rememberDoc(before);
    waveChanged();
}
static void deleteWave() {
    const Doc before = now();
    std::fill(wave.begin(), wave.end(), 0.f);
    if (allBlank()) { stopTone(); mixGain = 1; }
    rememberDoc(before);
    waveChanged();
}
static void loadShape(int s) {
    Wave before = wave;
    for (int i = 0; i < WAVE_N; i++) {
        const double p = (double)i / WAVE_N;
        double v = 0;
        if (s == 0) v = sin(TAU * p);
        if (s == 1) v = p < .25 ? 4 * p : p < .75 ? 2 - 4 * p : 4 * p - 4;
        if (s == 2) v = p < .5 ? 1 : -1;
        if (s == 3) v = p < .5 ? 2 * p : 2 * p - 2;
        wave[i] = (float)(v * 0.8);
    }
    remember(before);
    waveChanged();
}

static void reverseWave() {
    const Wave before = wave;
    std::reverse(wave.begin() + 1, wave.end());
    remember(before);
    waveChanged();
}
static double peak() {
    double p = 0;
    for (float v : wave) p = max(p, (double)fabsf(v));
    return p;
}
static const double PEAK_STEP = 0.05;
static void scaleWave(int dir) {                    // the caller records undo
    const double p = peak(), t = p / PEAK_STEP;
    const double to = std::clamp((dir > 0 ? floor(t + 1.001) : ceil(t - 1.001)) * PEAK_STEP, PEAK_STEP, 1.0);
    for (float& v : wave) v = (float)std::clamp(v * to / p, -1.0, 1.0);
    waveChanged();
}
static bool canFit(double* mid = nullptr, double* half = nullptr) {
    const auto mm = std::minmax_element(wave.begin(), wave.end());
    const double m = (*mm.first + *mm.second) / 2.0, h = (*mm.second - *mm.first) / 2.0;
    if (mid) { *mid = m; *half = h; }
    return h > 0.002 && (fabs(m) > 1e-3 || fabs(h - FULL) > 1e-3);
}
static bool canFitMix() { return fabs(fitGain() - mixGain) > 1e-3 * mixGain; }
// Fills the paper with the selected layer, then with the combined wave. The second part
// scales the whole mix, so the balance between layers stays as the sliders have it.
static void fitWave() {
    const Doc before = now();
    double m, h;
    if (picked && canFit(&m, &h)) for (float& v : wave) v = (float)((v - m) / h * FULL);
    waveChanged();                                    // measures the new mix
    mixGain = fitGain();
    if (fabs(mixGain - 1) < 1e-3) mixGain = 1;
    waveChanged();
    rememberDoc(before);
}

// Mirror mode: every edit is also made on the other side of the middle, flipped both
// left to right and upside down, so a bump on one side is a dip on the other.
static bool mirror = false;
static Wave flipped(const Wave& w) {
    Wave f(WAVE_N);
    for (int i = 0; i < WAVE_N; i++) f[i] = -w[(WAVE_N - i) & (WAVE_N - 1)];
    return f;
}
// The half being worked on comes from the edit itself, the other half from its mirror image.
static Wave joinHalves(const Wave& edit, const Wave& image, bool left) {
    Wave w = left ? edit : image;
    const Wave& other = left ? image : edit;
    std::copy(other.begin() + WAVE_N / 2 + 1, other.end(), w.begin() + WAVE_N / 2 + 1);
    return w;
}
static Wave strokeStart;                      // the line as it was when the drag began
enum Tool { DRAW, NUDGE, SMOOTH, SHARPEN, ERASE };
static int tool = DRAW;
static double brush[] = {0, WAVE_N / 14., WAVE_N / 14., WAVE_N / 14., WAVE_N / 28.};   // half-width per tool, in samples
static int radius() { return (int)lround(brush[tool]); }
static void resizeBrush(double notches) {
    if (tool != DRAW) brush[tool] = std::clamp(brush[tool] * pow(1.15, notches), 8.0, WAVE_N / 2 - 1.0);
}
static double lastX, lastY;                   // last stroke point: sample index, height

static double falloff(double d, double r) { return d >= r ? 0 : 0.5 + 0.5 * cos(TAU / 2 * d / r); }

// Nudge bends the line around the point where the drag began. Each drag locks to
// one direction, and is worked out from the original line, so dragging back undoes it.
enum Axis { UNDECIDED, VERTICAL, HORIZONTAL };
static int nudgeAxis;
static double nudgeX, nudgeY, nudgeDx, nudgeDy;   // start point, and distance dragged
static double nudgeReach() {
    // A long sideways pull takes in a wider area, so the line can't fold over itself.
    return nudgeAxis == HORIZONTAL ? max((double)radius(), fabs(nudgeDx) * 1.7) : radius();
}
static Wave nudged(const Wave& start) {
    const int c = (int)lround(nudgeX);
    const double reach = nudgeReach();
    const int B = (int)reach;
    Wave w = start;
    for (int d = -B; d <= B; d++) {
        float& v = w[(c + d) & (WAVE_N - 1)];
        if (nudgeAxis == VERTICAL) {
            v = (float)std::clamp(v + nudgeDy * falloff(abs(d), reach), -1.0, 1.0);
            continue;
        }
        double lo = -reach, hi = reach;           // find which original point lands here
        for (int k = 0; k < 24; k++) {
            const double mid = (lo + hi) / 2;
            (mid + nudgeDx * falloff(fabs(mid), reach) < d ? lo : hi) = mid;
        }
        const double from = floor(lo), part = lo - from;
        const int i = c + (int)from;
        v = (float)(start[i & (WAVE_N - 1)] * (1 - part) + start[(i + 1) & (WAVE_N - 1)] * part);
    }
    return w;
}
static void nudge() {
    if (nudgeAxis == UNDECIDED) return;
    const double limit = (WAVE_N / 2 - 1) / 1.7;
    nudgeDx = std::clamp(nudgeDx, -limit, limit);
    wave = nudged(strokeStart);
    if (mirror) wave = joinHalves(wave, flipped(nudged(flipped(strokeStart))), nudgeX < WAVE_N / 2);
    waveChanged();
}
struct Knot { int at; float v; };
// The high and low points of the repeating wave, in order, for one full cycle.
static std::vector<Knot> peaksOf(const Wave& w) {
    const int M = WAVE_N - 1;
    const auto mm = std::minmax_element(w.begin(), w.end());
    const float range = *mm.second - *mm.first;
    if (range < 0.01f) return {};
    const float wobble = max(0.01f, range * 0.03f);   // smaller ups and downs aren't peaks
    const int start = (int)(mm.second - w.begin());
    std::vector<Knot> knots = {{0, w[start]}};         // positions count on from the highest point
    int dir = -1;                                     // -1: heading for a low, 1: for a high
    Knot best = knots[0];
    for (int i = 1; i <= WAVE_N; i++) {
        const float v = w[(start + i) & M];
        if ((v - best.v) * dir > 0) best = {i, v};
        else if ((best.v - v) * dir > wobble) { knots.push_back(best); best = {i, v}; dir = -dir; }
    }
    for (Knot& k : knots) {                           // a flat top gets its point in the middle
        int a = k.at, b = k.at;
        while (k.at - a < WAVE_N / 2 && fabsf(w[(start + a - 1) & M] - k.v) < 1e-4f) a--;
        while (b - k.at < WAVE_N / 2 && fabsf(w[(start + b + 1) & M] - k.v) < 1e-4f) b++;
        k.at = (a + b) / 2;
    }
    for (Knot& k : knots) k.at += start;
    return knots;
}

// Sharpen pulls the covered area toward straight runs between its high and low points,
// joining the untouched line at the edges. Worked out from the original line each time.
static std::vector<Knot> sharpPeaks;
static Wave sharpness;                                // 0..1: how far each point has been pulled
static int sharpFrom, sharpTo;                        // area covered; may run past either end
static void beginSharpen() {
    sharpPeaks = peaksOf(wave);
    sharpness.assign(WAVE_N, 0.f);
    sharpFrom = WAVE_N; sharpTo = 0;
}
static void sharpenArea(int a, int b, const Wave& amount) {
    const int M = WAVE_N - 1;
    if (b - a >= WAVE_N) { a = sharpPeaks[0].at; b = a + WAVE_N; }
    std::vector<Knot> run = {{a, strokeStart[a & M]}};
    for (int turn = -3; turn <= 3; turn++)
        for (const Knot& k : sharpPeaks) {
            const int at = k.at + turn * WAVE_N;
            if (at > run.back().at && at < b) run.push_back({at, k.v});
        }
    run.push_back({b, strokeStart[b & M]});
    for (size_t k = 0; k + 1 < run.size(); k++)
        for (int i = run[k].at; i < run[k + 1].at; i++) {
            const float to = run[k].v + (run[k + 1].v - run[k].v) * (i - run[k].at) / (run[k + 1].at - run[k].at);
            wave[i & M] = strokeStart[i & M] + (to - strokeStart[i & M]) * amount[i & M];
        }
}
static void sharpenAt(int c, int B) {
    if (sharpPeaks.empty()) return;
    sharpFrom = min(sharpFrom, c - B);
    sharpTo = max(sharpTo, c + B);
    for (int d = -B; d <= B; d++) {
        float& s = sharpness[(c + d) & (WAVE_N - 1)];
        s += (float)((1 - s) * falloff(abs(d), B) * 0.2);
    }
    wave = strokeStart;
    if (!mirror) { sharpenArea(sharpFrom, sharpTo, sharpness); return; }
    Wave amount(WAVE_N);
    for (int i = 0; i < WAVE_N; i++) amount[i] = max(sharpness[i], sharpness[(WAVE_N - i) & (WAVE_N - 1)]);
    // The area and its image become one where they meet, in the middle or at the ends.
    const int a = sharpFrom, b = sharpTo;
    const bool middle = a <= WAVE_N / 2 && b >= WAVE_N / 2, ends = a <= 0 || b >= WAVE_N;
    if (middle && ends) sharpenArea(0, WAVE_N, amount);
    else if (middle) sharpenArea(min(a, WAVE_N - b), max(b, WAVE_N - a), amount);
    else if (a <= 0) sharpenArea(min(a, -b), max(b, -a), amount);
    else if (b >= WAVE_N) sharpenArea(min(a, 2 * WAVE_N - b), max(b, 2 * WAVE_N - a), amount);
    else { sharpenArea(a, b, amount); sharpenArea(WAVE_N - b, WAVE_N - a, amount); }
}
static void applyTool(double x, double y) {           // Draw, Smooth, Sharpen, Erase
    const int B = radius();
    if (tool == DRAW) {
        const int a = (int)lround(lastX), b = (int)lround(x), n = abs(b - a), dir = b < a ? -1 : 1;
        for (int k = 0; k <= n; k++) wave[a + dir * k] = (float)(n ? lastY + (y - lastY) * k / n : y);
    } else {
        const int steps = max(1, (int)(fabs(x - lastX) / max(2, B / 6)));
        for (int s = 1; s <= steps; s++) {
            const int c = (int)lround(lastX + (x - lastX) * s / steps);
            if (tool == ERASE) {
                for (int i = max(0, c - B); i <= min(WAVE_N - 1, c + B); i++) wave[i] = 0;
                continue;
            }
            if (tool == SHARPEN) { sharpenAt(c, B); continue; }
            const int R = max(3, B / 6);
            const Wave src = wave;
            double sum = 0;
            for (int j = -R; j <= R; j++) sum += src[(c - B + j) & (WAVE_N - 1)];
            for (int d = -B; d <= B; d++) {
                const int i = (c + d) & (WAVE_N - 1);
                wave[i] += (float)((sum / (2 * R + 1) - src[i]) * falloff(abs(d), B));
                sum += src[(i + R + 1) & (WAVE_N - 1)] - src[(i - R) & (WAVE_N - 1)];
            }
        }
    }
}
static void strokePart(double x, double y) {
    if (mirror && tool != SHARPEN) {
        const Wave before = wave;
        applyTool(x, y);
        const Wave edit = wave;
        wave = flipped(before);
        applyTool(x, y);
        wave = joinHalves(edit, flipped(wave), lastX + x < WAVE_N);
    } else applyTool(x, y);
    lastX = x; lastY = y;
}
static void strokeWithin(double x, double y) {
    x = std::clamp(x, 0.0, WAVE_N - 1.0);
    const double half = WAVE_N / 2;
    if (mirror && (lastX - half) * (x - half) < 0)    // crossing the middle: one side at a time
        strokePart(half, lastY + (y - lastY) * (half - lastX) / (x - lastX));
    strokePart(x, y);
}
// A layer that repeats can be edited at any of its repeats. Positions here count samples
// along all of them; a drag from one repeat into the next carries on at its start.
static double lastU;
static double alongRepeats(double u) { return std::clamp(u, 0.0, (double)WAVE_N * layers[active].repeat - 1); }
static void strokeTo(double u, double y) {
    u = alongRepeats(u);
    y = std::clamp(y, -1.0, 1.0);
    int cell = (int)(lastU / WAVE_N);
    const int last = (int)(u / WAVE_N), dir = last > cell ? 1 : -1;
    while (cell != last) {
        const double edge = (double)WAVE_N * (dir > 0 ? cell + 1 : cell);
        const double at = lastY + (y - lastY) * (u == lastU ? 0 : (edge - lastU) / (u - lastU));
        strokeWithin(dir > 0 ? WAVE_N - 1 : 0, at);
        cell += dir;
        lastU = edge; lastY = at;
        lastX = dir > 0 ? 0 : WAVE_N - 1;
    }
    strokeWithin(u - (double)cell * WAVE_N, y);
    lastU = u;
    waveChanged();
}

// ---------- files ----------
static std::vector<Layer> savedLayers(1);
static double savedGain = 1;
static MixMode savedMode = ADD;
static std::wstring filePath;
static bool dirty() { layers[active].w = wave; return mixGain != savedGain || mixMode != savedMode || !(layers == savedLayers); }
static void updateTitle() {
    static std::wstring shown;
    std::wstring name = filePath.empty() ? L"" : filePath.substr(filePath.find_last_of(L"\\/") + 1);
    if (name.empty() && dirty()) name = L"Untitled";
    std::wstring t = (dirty() ? L"*" : L"") + name + (name.empty() ? L"" : L" - ") + L"WaveSketch";
    if (t != shown) { shown = t; SetWindowTextW(hwnd, t.c_str()); }
}
static bool writeFile(const std::wstring& path) {
    // Write a new file first, so a failed save can't damage the old one.
    const std::wstring tmp = path + L".tmp";
    FILE* f = _wfopen(tmp.c_str(), L"wb");
    if (!f) return false;
    const Doc d = now();
    fprintf(f, "WaveSketch 4\nvolume %.4f\npitch %.4f\nlayers %d selected %d\nheight %.9g\nmode %d\n", volume, note, (int)d.layers.size(), d.active, d.gain, (int)d.mode);
    for (const Layer& l : d.layers) {
        fprintf(f, "layer %d on %d level %.4f repeat %d points %d\n", l.id + 1, l.on, l.level, l.repeat, WAVE_N);
        for (float v : l.w) fprintf(f, "%.9g\n", v);
    }
    const bool bad = ferror(f);
    if (fclose(f) || bad || !MoveFileExW(tmp.c_str(), path.c_str(), MOVEFILE_REPLACE_EXISTING)) {
        DeleteFileW(tmp.c_str());
        return false;
    }
    return true;
}
static bool readFile(const std::wstring& path) {
    FILE* f = _wfopen(path.c_str(), L"rb");
    if (!f) return false;
    double v = 0, n = 0;
    int ver = 0, count = 1;
    Doc d = {{}, 0, 1, ADD};
    bool ok = fscanf(f, "WaveSketch %d volume %lf pitch %lf", &ver, &v, &n) == 3 && std::isfinite(v) && std::isfinite(n);
    if (ok && ver >= 2 && ver <= 4) ok = fscanf(f, " layers %d selected %d", &count, &d.active) == 2 && count >= 1 && count <= MAX_LAYERS;
    else ok = ok && ver == 1;                         // files from before there were layers
    if (ok && ver >= 3) ok = fscanf(f, " height %lf", &d.gain) == 1 && d.gain >= 0.05 && d.gain <= 20;
    if (ok && ver == 4) {
        int mode = 0;
        ok = fscanf(f, " mode %d", &mode) == 1 && mode >= ADD && mode <= BEND;
        d.mode = (MixMode)mode;
    }
    unsigned used = 0;
    for (int k = 0; ok && k < count; k++) {
        Layer l;
        int points = 0;
        if (ver >= 2) {
            int on = 1;
            ok = fscanf(f, " layer %d", &l.id) == 1 && (ver == 2 || fscanf(f, " on %d", &on) == 1) &&
                 fscanf(f, " level %lf repeat %d", &l.level, &l.repeat) == 2 && std::isfinite(l.level) &&
                 l.id >= 1 && l.id <= MAX_LAYERS && !(used >> l.id & 1) && l.repeat >= 1 && l.repeat <= MAX_REPEAT;
            if (!ok) break;
            l.on = on != 0;
            used |= 1u << l.id--;
            l.level = std::clamp(l.level, 0.0, 1.0);
        }
        ok = fscanf(f, " points %d", &points) == 1 && points == WAVE_N;
        for (int i = 0; ok && i < WAVE_N; i++) {
            ok = fscanf(f, "%f", &l.w[i]) == 1 && std::isfinite(l.w[i]);
            l.w[i] = std::clamp(l.w[i], -1.f, 1.f);
        }
        d.layers.push_back(l);
    }
    fclose(f);
    if (!ok) return false;
    volume = std::clamp(v, 0.0, 1.0);
    note = std::clamp(n, NOTE_LO, NOTE_HI);
    d.active = std::clamp(d.active, 0, count - 1);
    picked = true;
    mixMode = d.mode;
    showDoc(d);
    undoList.clear(); redoList.clear();
    pushParams();
    return true;
}
static bool askPath(bool saving, std::wstring& path) {
    wchar_t buf[4096] = L"";
    if (saving) wcsncpy(buf, filePath.empty() ? L"My wave" : filePath.c_str(), 4095);
    OPENFILENAMEW o = {};
    o.lStructSize = sizeof o;
    o.hwndOwner = hwnd;
    o.lpstrFilter = L"WaveSketch files (*.wavesketch)\0*.wavesketch\0All files\0*.*\0";
    o.lpstrFile = buf;
    o.nMaxFile = 4096;
    o.lpstrDefExt = L"wavesketch";
    o.Flags = OFN_NOCHANGEDIR | OFN_HIDEREADONLY | (saving ? OFN_OVERWRITEPROMPT | OFN_PATHMUSTEXIST : OFN_FILEMUSTEXIST);
    if (!(saving ? GetSaveFileNameW(&o) : GetOpenFileNameW(&o))) return false;
    path = buf;
    return true;
}
static bool save(bool as) {
    std::wstring path = filePath;
    if ((as || path.empty()) && !askPath(true, path)) return false;
    if (!writeFile(path)) {
        MessageBoxW(hwnd, (L"Couldn't save to\n" + path + L"\n\nTry a different folder.").c_str(), L"WaveSketch", MB_ICONWARNING);
        return false;
    }
    filePath = path;
    savedLayers = now().layers;
    savedGain = mixGain;
    savedMode = mixMode;
    return true;
}
static bool okToDiscard() {
    if (!dirty()) return true;
    const int a = MessageBoxW(hwnd, L"Save changes to this wave?", L"WaveSketch", MB_YESNOCANCEL | MB_ICONQUESTION);
    return a == IDNO || (a == IDYES && save(false));
}
static void openPath(const std::wstring& path) {
    if (!readFile(path)) {
        MessageBoxW(hwnd, (L"This isn't a WaveSketch file, or it's damaged:\n" + path).c_str(), L"WaveSketch", MB_ICONWARNING);
        return;
    }
    filePath = path;
    savedLayers = now().layers;
    savedGain = mixGain;
    savedMode = mixMode;
}
static void openDialog() {
    std::wstring path;
    if (okToDiscard() && askPath(false, path)) openPath(path);
}

// With nothing drawn there's nothing to play, so blink "Draw one wave here" instead.
static const UINT_PTR BLINK_TIMER = 2;
static int blinks = 0;                                // half-blinks left; odd means hidden
static void startBlink() {
    if (blinks) return;
    blinks = 7;
    SetTimer(hwnd, BLINK_TIMER, 180, nullptr);
    InvalidateRect(hwnd, nullptr, FALSE);
}
static bool nudgeToDraw() {
    if (!allBlank()) return false;
    startBlink();
    return true;
}

// ---------- piano ----------
static const wchar_t* KEY_NOTE[] = {L"C", L"C\u266F", L"D", L"D\u266F", L"E", L"F", L"F\u266F", L"G", L"G\u266F", L"A", L"A\u266F", L"B", L"C"};
static const wchar_t KEY_CHAR[] = L"AWSEDFTGYHUJK";
static RectF keyRect[KEYS];
static int octave = 4;                                // C4 is middle C; up to C8-C9
static unsigned typedKeys;                            // held on the computer keyboard
static int mouseKey = -1;                             // held with the mouse
static bool isBlack(int k) { return KEY_NOTE[k][1] != 0; }
static void updateKeys() {
    const unsigned now = typedKeys | (mouseKey >= 0 ? 1u << mouseKey : 0), was = keysHeld;
    if (now == was) return;
    for (int k = 0; k < KEYS; k++)
        if ((now & ~was) >> k & 1) { keyFreq[k] = noteFreq(12 * (octave + 1) + k); keyPresses[k]++; }
    if (now & ~was) { stopTone(); ensureAudio(); nudgeToDraw(); }   // a key takes over from the Play tone
    keysHeld = now;
    InvalidateRect(hwnd, nullptr, FALSE);
}
// Circular keys: twelve equal slots around the rim, clockwise from C at the top. The
// naturals widen toward the middle, the sharps stop short, and the center is the high C.
static bool ring12 = false;
static PointF ringMid;
static float ringR = 0;                               // outer radius
static const float RIM = 0.62f, HUB = 0.30f;          // where sharps stop, and the center pad, as parts of it
static const int NATURAL[] = {0, 2, 4, 5, 7, 9, 11};
static int keyAt(float x, float y) {
    if (ring12) {
        const float dx = x - ringMid.X, dy = y - ringMid.Y, d = sqrtf(dx * dx + dy * dy);
        if (!pianoOpen || d > ringR) return -1;
        if (d < HUB * ringR) return 12;
        const double turn = fmod(atan2(dx, -dy) / TAU + 1, 1.0);     // 0..1 clockwise from the top
        return d > RIM * ringR ? min(11, (int)(turn * 12)) : NATURAL[min(6, (int)(turn * 7))];
    }
    for (int black = 1; black >= 0; black--)          // black keys lie on top
        for (int k = 0; k < KEYS; k++)
            if (isBlack(k) == !!black && keyRect[k].Contains(x, y)) return k;
    return -1;
}

// ---------- layout (in 96-dpi units) ----------
enum Id { NONE, B_DRAW, B_NUDGE, B_SMOOTH, B_SHARPEN, B_ERASE, B_MIRROR, B_UNDO, B_REDO, B_DELETE,
          B_OPEN, B_SAVE, B_SAVEAS, B_SINE, B_TRI, B_SQUARE, B_SAW, B_REVERSE, B_LESS, B_FIT, B_MORE, B_THEME, B_PLAY, B_STOP, B_PIANO, B_OCTUP, B_OCTDOWN,
          B_HORN, B_STRUCK, B_SUSDOWN, B_SUSUP, B_RING,
          B_VRESET, B_PRESET, B_DOWN, B_UP, B_LAYERS, B_ADDLAYER, B_REMOVELAYER, B_ADD, B_MULTIPLY, B_BEND, S_VOLUME, S_PITCH, ID_COUNT, PAPER, PIANO, SCROLLER, LAYERBOX,
          LAYER0 = 200 };
// Controls inside the layer list are numbered LAYER0 + PARTS * layer + part.
enum RowPart { ROW, FEWER, MOREREP, LEVEL, POWER, PARTS };
static bool isLayer(int id) { return id >= LAYER0; }
static int layerOf(int id) { return (id - LAYER0) / PARTS; }
static int partOf(int id) { return (id - LAYER0) % PARTS; }
static RectF R[ID_COUNT];
static const wchar_t* LABEL[ID_COUNT] = {L"", L"Draw", L"Nudge", L"Smooth", L"Sharpen", L"Erase", L"Mirror", L"Undo", L"Redo", L"Delete wave",
    L"Open", L"Save", L"Save as", L"Sine", L"Triangle", L"Square", L"Sawtooth", L"Reverse", L"", L"Fit", L"", L"Dark mode", L"Play", L"Stop", L"Keyboard", L"", L"", L"Horn", L"Piano", L"", L"", L"Layout", L"Reset", L"Reset", L"", L"", L"Layers", L"Add layer", L"Remove", L"Add", L"Multiply", L"Bend", L"Volume", L"Pitch"};
static RectF paper, cycle;
static float scale = 1, W, H;
static int hot, pressed, focusId;
static bool showFocus;
static float pressX, pressY;
static float mouseX = -1, mouseY = -1;

static const float PIANO_H = 188, RING_H = 300, ABOVE_MIN = 440;
static float pianoHeight() {                          // the circle takes more room when there is some
    return !pianoOpen ? 0 : ring12 ? std::clamp(H - ABOVE_MIN, PIANO_H, RING_H) : PIANO_H;
}
static float ruleY;
static RectF octaveLabel, sustainLabel, soundBox, octaveBox;
static const float LAYERS_W = 206, PANEL_W = LAYERS_W + 32, ROW_H = 68, ROW_STEP = 74;
static bool layersOpen = false;
static RectF listBox, layerBox;
static float listScroll = 0;
static float listExtra() { return max(0.f, layers.size() * ROW_STEP - (ROW_STEP - ROW_H) - listBox.Height); }
static RectF layerRect(int k, int part) {
    const RectF row(listBox.X, listBox.Y + k * ROW_STEP - listScroll, listBox.Width - (listExtra() > 0 ? 12 : 0), ROW_H);
    const float right = row.GetRight();
    if (part == FEWER) return RectF(right - 92, row.Y + 6, 26, 26);
    if (part == MOREREP) return RectF(right - 34, row.Y + 6, 26, 26);
    if (part == POWER) return RectF(row.X + 5, row.Y + 5, 36, 28);
    if (part == LEVEL) return RectF(row.X + 6, row.Y + 38, row.Width - 12, 24);
    return row;
}
static void scrollTo(float y) { listScroll = std::clamp(y, 0.f, listExtra()); }
static void reveal(int k) {
    const float top = k * ROW_STEP;
    if (top < listScroll) scrollTo(top);
    else if (top + ROW_H > listScroll + listBox.Height) scrollTo(top + ROW_H - listBox.Height);
    else scrollTo(listScroll);
}
static void layout() {
    RECT c; GetClientRect(hwnd, &c);
    W = c.right / scale; H = c.bottom / scale;
    const float bottom = H - pianoHeight();   // the piano opens below this
    const float m = 20;
    float x = m;
    for (int i = B_DRAW; i <= B_ERASE; i++) { R[i] = RectF(x, 16, 75, 36); x += 75; }
    x = W - m;
    auto right = [&](int id, float w, float gap) { x -= w; R[id] = RectF(x, 16, w, 36); x -= gap; };
    right(B_DELETE, 104, 12); right(B_REDO, 56, 6); right(B_UNDO, 56, 12);
    right(B_SAVEAS, 72, 6); right(B_SAVE, 56, 6); right(B_OPEN, 56, 12);
    R[B_MIRROR] = RectF(std::clamp(W / 2 - 46, R[B_ERASE].GetRight() + 6, max(R[B_ERASE].GetRight() + 6, x - 92)), 19, 92, 30);
    R[B_LAYERS] = RectF(m, 61, 92, 28);
    const float inset = layersOpen ? PANEL_W : 0;
    paper = RectF(m + inset, 99, W - 2 * m - inset, bottom - 99 - 152);
    R[B_ADDLAYER] = R[B_REMOVELAYER] = R[B_ADD] = R[B_MULTIPLY] = R[B_BEND] = listBox = layerBox = RectF();
    if (layersOpen) {
        layerBox = RectF(m, paper.Y, LAYERS_W + 20, paper.Height);
        R[B_ADDLAYER] = RectF(m + 10, paper.Y + 10, 100, 34);
        R[B_REMOVELAYER] = RectF(m + 116, paper.Y + 10, 100, 34);
        listBox = RectF(m + 10, paper.Y + 52, LAYERS_W, paper.Height - 106);
        for (int i = 0; i < 3; i++) R[B_ADD + i] = RectF(m + 10 + i * 70, paper.GetBottom() - 44, 66, 34);
    }
    scrollTo(listScroll);
    const float side = paper.Width * 0.1f;
    cycle = RectF(paper.X + side, paper.Y + 18, paper.Width - 2 * side, paper.Height - 36);
    const float ry = paper.GetBottom() + 12;
    x = m + 78;
    const float sw[] = {58, 78, 70, 88};
    for (int i = 0; i < 4; i++) { R[B_SINE + i] = RectF(x, ry, sw[i], 30); x += sw[i] + 6; }
    x += 10;
    R[B_REVERSE] = RectF(x, ry, 70, 30); x += 70 + 16 + 72;
    R[B_LESS] = RectF(x, ry, 30, 30);
    R[B_FIT] = RectF(x + 34, ry, 44, 30);
    R[B_MORE] = RectF(x + 82, ry, 30, 30);
    R[B_THEME] = RectF(W - m - 118, ry, 118, 30);
    const float by = bottom - 80;
    R[B_PLAY] = RectF(m, by, 112, 52);
    R[B_STOP] = RectF(m + 120, by, 96, 52);
    R[B_PIANO] = RectF(m + 224, by, 120, 52);
    R[B_OCTUP] = R[B_OCTDOWN] = octaveLabel = RectF();
    R[B_HORN] = R[B_STRUCK] = R[B_SUSDOWN] = R[B_SUSUP] = R[B_RING] = RectF();
    for (RectF& k : keyRect) k = RectF();
    if (pianoOpen) {
        const float leftW = 176, rightW = 76, space = 16, kh = 150, tall = pianoHeight() - 38;
        const float kw = min(120.f, (W - 2 * m - leftW - rightW - 2 * space) / 8);
        const float keysW = ring12 ? tall + 16 : 8 * kw;
        const float side = (W - keysW - leftW - rightW - 2 * space) / 2, left = side + leftW + space;
        const float keysTop = bottom + 18, top = keysTop + (tall - kh) / 2;
        ruleY = bottom - 2;
        ringR = tall / 2;
        ringMid = PointF(left + keysW / 2, keysTop + ringR);
        int white = 0;
        for (int k = 0; k < KEYS && !ring12; k++) {
            if (isBlack(k)) keyRect[k] = RectF(left + white * kw - kw * 0.3f, top, kw * 0.6f, kh * 0.6f);
            else keyRect[k] = RectF(left + white++ * kw, top, kw, kh);
        }
        soundBox = RectF(side, top, leftW, kh);
        R[B_RING] = RectF(side + 90, top + 98, 76, 44);
        R[B_HORN] = RectF(side + 10, top + 100, 72, 40);
        R[B_STRUCK] = RectF(side + 10, top + 10, 72, 40);
        R[B_SUSDOWN] = RectF(side + 90, top + 10, 36, 40);
        R[B_SUSUP] = RectF(side + 130, top + 10, 36, 40);
        sustainLabel = RectF(side + 84, top + 50, 88, 44);
        octaveBox = RectF(left + keysW + space, top, rightW, kh);
        R[B_OCTUP] = RectF(octaveBox.X + 16, top + 10, 44, 40);
        octaveLabel = RectF(octaveBox.X, top + 53, rightW, 44);
        R[B_OCTDOWN] = RectF(octaveBox.X + 16, top + 100, 44, 40);
    }
    const float sx = m + 224 + 120 + 26, avail = W - m - sx, gap = 28;
    const float vw = (avail - gap) * 0.36f;
    const float px = sx + vw + gap, pw = avail - gap - vw;
    R[S_VOLUME] = RectF(sx, by + 28, vw, 32);
    R[B_VRESET] = RectF(sx + vw - 54, by - 4, 54, 26);
    R[B_PRESET] = RectF(px + pw - 54, by - 4, 54, 26);
    R[B_DOWN] = RectF(px, by + 28, 32, 32);
    R[S_PITCH] = RectF(px + 38, by + 28, pw - 76, 32);
    R[B_UP] = RectF(px + pw - 32, by + 28, 32, 32);
}
static bool enabled(int id) {
    if (isLayer(id)) {
        if (!layersOpen || layerOf(id) >= (int)layers.size()) return false;
        const int n = layers[layerOf(id)].repeat;
        return partOf(id) == FEWER ? n > 1 : partOf(id) == MOREREP ? n < MAX_REPEAT : true;
    }
    switch (id) {
        case B_ADD: case B_MULTIPLY: case B_BEND: return layersOpen;
        case B_ADDLAYER: return layersOpen && layers.size() < MAX_LAYERS;
        case B_REMOVELAYER: return layersOpen && picked && layers.size() > 1;
        case B_SINE: case B_TRI: case B_SQUARE: case B_SAW: return picked;
        case B_UNDO: return !undoList.empty();
        case B_REDO: return !redoList.empty();
        case B_DELETE: return picked && !blank();
        case B_PLAY: return !playing;
        case B_STOP: return playing;
        case B_HORN: case B_STRUCK: case B_RING: return pianoOpen;
        case B_SUSUP: return pianoOpen && struck && sustain < SUSTAINS - 1;
        case B_SUSDOWN: return pianoOpen && struck && sustain > 0;
        case B_OCTUP: return pianoOpen && octave < 8;
        case B_OCTDOWN: return pianoOpen && octave > 0;
        case B_SAVE: return dirty();
        case B_SAVEAS: return !allBlank();
        case B_REVERSE: return picked && !blank();
        case B_LESS: return picked && peak() > PEAK_STEP * 1.001;
        case B_MORE: return picked && !blank() && peak() < 0.999;
        case B_FIT: return (picked && canFit()) || canFitMix();
        case B_VRESET: return volume != VOLUME_DEFAULT;
        case B_PRESET: return note != NOTE_DEFAULT;
        case B_DOWN: return note > NOTE_LO;
        case B_UP: return note < NOTE_HI;
    }
    return true;
}
static int hit(float x, float y) {
    for (int i = 1; i < ID_COUNT; i++) if (R[i].Contains(x, y)) return i;
    if (listBox.Contains(x, y)) {
        if (listExtra() > 0 && x > listBox.GetRight() - 12) return SCROLLER;
        for (int k = 0; k < (int)layers.size(); k++)
            for (int part = POWER; part >= ROW; part--)
                if (layerRect(k, part).Contains(x, y)) return LAYER0 + PARTS * k + part;
        return LAYERBOX;
    }
    if (layerBox.Contains(x, y)) return LAYERBOX;
    return paper.Contains(x, y) ? PAPER : keyAt(x, y) >= 0 ? PIANO : NONE;
}

// ---------- drawing ----------
struct Theme { Color desk, sheet, grid, axis, text, muted, ink, inkHover, onInk, ghost, band, surface, hover, edge, off, red; };
static const Theme LIGHT = {
    {255, 220, 229, 225}, {255, 252, 253, 251}, {255, 217, 233, 224}, {255, 176, 207, 191}, {255, 27, 36, 54}, {255, 82, 98, 100},
    {255, 32, 64, 190}, {255, 24, 50, 158}, {255, 255, 255, 255}, {80, 32, 64, 190}, {26, 32, 64, 190},
    {255, 255, 255, 255}, {255, 238, 243, 240}, {255, 168, 185, 179}, {255, 134, 150, 146}, {255, 176, 42, 48}};
static const Theme NIGHT = {
    {255, 21, 28, 32}, {255, 28, 37, 42}, {255, 39, 51, 56}, {255, 68, 88, 94}, {255, 230, 236, 234}, {255, 160, 178, 176},
    {255, 130, 160, 255}, {255, 160, 183, 255}, {255, 16, 22, 28}, {95, 130, 160, 255}, {30, 130, 160, 255},
    {255, 38, 49, 55}, {255, 50, 63, 70}, {255, 72, 90, 97}, {255, 112, 130, 132}, {255, 255, 140, 135}};
static Theme T = LIGHT;
static bool dark = false;
static Color layerColor(int id, int alpha = 255) {
    static const int C[2][MAX_LAYERS] = {
        {0x2846D2, 0xD2560A, 0x00866E, 0xBE2888, 0x9A7400, 0x0085B8, 0x8A4A2C, 0x5B8A12},
        {0x82A0FF, 0xFF9D57, 0x43CFB2, 0xF57FCB, 0xE3BE4A, 0x5CC6F2, 0xD6A284, 0xA6D15C}};
    const int c = C[dark][id];
    return Color((BYTE)alpha, c >> 16 & 255, c >> 8 & 255, c & 255);
}

static void applyTheme() {
    T = dark ? NIGHT : LIGHT;
    const BOOL on = dark;
    DwmSetWindowAttribute(hwnd, 20 /* dark title bar */, &on, sizeof on);
    SetWindowPos(hwnd, nullptr, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_FRAMECHANGED);
}
static const wchar_t* SETTINGS = L"Software\\WaveSketch";
static void loadSettings() {
    DWORD v = 0, size = sizeof v;
    ring12 = RegGetValueW(HKEY_CURRENT_USER, SETTINGS, L"CircularKeys", RRF_RT_REG_DWORD, nullptr, &v, &size) == ERROR_SUCCESS && v;
    v = 0; size = sizeof v;
    dark = RegGetValueW(HKEY_CURRENT_USER, SETTINGS, L"DarkMode", RRF_RT_REG_DWORD, nullptr, &v, &size) == ERROR_SUCCESS && v;
    applyTheme();
}
static void toggleTheme() {
    dark = !dark;
    const DWORD v = dark;
    RegSetKeyValueW(HKEY_CURRENT_USER, SETTINGS, L"DarkMode", REG_DWORD, &v, sizeof v);
    applyTheme();
}

static void roundPath(GraphicsPath& p, RectF r, float d) {
    p.AddArc(r.X, r.Y, d, d, 180, 90);
    p.AddArc(r.GetRight() - d, r.Y, d, d, 270, 90);
    p.AddArc(r.GetRight() - d, r.GetBottom() - d, d, d, 0, 90);
    p.AddArc(r.X, r.GetBottom() - d, d, d, 90, 90);
    p.CloseFigure();
}
static void text(Graphics& g, const std::wstring& s, RectF r, Color c, float size = 14, StringAlignment al = StringAlignmentCenter, int style = FontStyleRegular) {
    FontFamily fam(L"Segoe UI");
    const bool have = fam.IsAvailable();
    Font f(have ? &fam : FontFamily::GenericSansSerif(), size, style, UnitPixel);
    SolidBrush b(c);
    StringFormat sf(StringFormatFlagsNoWrap);
    sf.SetAlignment(al);
    sf.SetLineAlignment(StringAlignmentCenter);
    g.DrawString(s.c_str(), -1, &f, r, &sf, &b);
}
static void ring(Graphics& g, RectF r) {
    r.Inflate(3, 3);
    GraphicsPath p; roundPath(p, r, 14);
    Pen pen(T.ink, 2); g.DrawPath(&pen, &p);
}
static void button(Graphics& g, int id) {
    RectF r = R[id];
    if (r.Width <= 0) return;
    const bool on = enabled(id), sel = (id >= B_DRAW && id <= B_ERASE && tool == id - B_DRAW) || (id == B_PIANO && pianoOpen) || (id == B_LAYERS && layersOpen) || (id >= B_ADD && id <= B_BEND && mixMode == id - B_ADD) ||
                                   (id == B_HORN && !struck) || (id == B_STRUCK && struck);
    const bool primary = id == B_PLAY && on;
    Color fill = sel ? T.text : primary ? T.ink : hot == id && on ? T.hover : on ? T.surface : T.desk;
    if (primary && hot == id) fill = T.inkHover;
    Color ink = sel ? T.surface : primary ? T.onInk : !on ? T.off : id == B_DELETE ? T.red : T.text;
    RectF box = r;
    if (id >= B_DRAW && id <= B_ERASE) box.Width -= 6;
    GraphicsPath p; roundPath(p, box, 10);
    SolidBrush b(fill); g.FillPath(&b, &p);
    if (!sel && !primary) { Pen e(T.edge, 1); g.DrawPath(&e, &p); }
    if (id == B_PLAY || id == B_STOP) {
        const float cx = box.X + 30, cy = box.Y + box.Height / 2;
        SolidBrush ib(ink);
        if (id == B_PLAY) { PointF t[] = {{cx - 6, cy - 8}, {cx - 6, cy + 8}, {cx + 8, cy}}; g.FillPolygon(&ib, t, 3); }
        else g.FillRectangle(&ib, cx - 7, cy - 7, 14.f, 14.f);
        text(g, LABEL[id], RectF(cx + 12, box.Y, box.GetRight() - cx - 20, box.Height), ink, 16, StringAlignmentCenter, FontStyleBold);
    } else if (id == B_PIANO) {                       // arrow: down to open, up to close
        text(g, LABEL[id], RectF(box.X + 4, box.Y, box.Width - 28, box.Height), ink, 14);
        const float cx = box.GetRight() - 20, cy = box.Y + box.Height / 2, up = pianoOpen ? 1.f : -1.f;
        const PointF v[] = {{cx - 6, cy + 3 * up}, {cx, cy - 3 * up}, {cx + 6, cy + 3 * up}};
        Pen pen(ink, 2);
        pen.SetStartCap(LineCapRound); pen.SetEndCap(LineCapRound); pen.SetLineJoin(LineJoinRound);
        g.DrawLines(&pen, v, 3);
    } else if (id == B_LAYERS) {                      // arrow: right to open, left to close
        text(g, LABEL[id], RectF(box.X + 4, box.Y, box.Width - 26, box.Height), ink, 13);
        const float cx = box.GetRight() - 17, cy = box.Y + box.Height / 2, out = layersOpen ? -1.f : 1.f;
        const PointF v[] = {{cx - 2.5f * out, cy - 5}, {cx + 2.5f * out, cy}, {cx - 2.5f * out, cy + 5}};
        Pen pen(ink, 2);
        pen.SetStartCap(LineCapRound); pen.SetEndCap(LineCapRound); pen.SetLineJoin(LineJoinRound);
        g.DrawLines(&pen, v, 3);
    } else if (id == B_DOWN || id == B_UP || id == B_LESS || id == B_MORE || id == B_OCTUP || id == B_OCTDOWN || id == B_SUSUP || id == B_SUSDOWN) {
        const float cx = box.X + box.Width / 2, cy = box.Y + box.Height / 2;
        SolidBrush ib(ink);
        g.FillRectangle(&ib, cx - 6, cy - 1, 12.f, 2.f);
        if (id == B_UP || id == B_MORE || id == B_OCTUP || id == B_SUSUP) g.FillRectangle(&ib, cx - 1, cy - 6, 2.f, 12.f);
    } else text(g, id == B_DELETE && layers.size() > 1 ? L"Clear layer" : LABEL[id], box, ink, (id >= B_SINE && id <= B_FIT) || id == B_VRESET || id == B_PRESET || (id >= B_ADDLAYER && id <= B_BEND) ? 13.f : 14.f);
    if (showFocus && focusId == id) ring(g, box);
}
static void toggleSwitch(Graphics& g, int id, bool on) {
    const RectF r = R[id];
    if (r.Width <= 0) return;
    const bool stacked = id == B_RING;                // label above the switch instead of beside it
    if (stacked) text(g, LABEL[id], RectF(r.X, r.Y, r.Width, 18), T.muted, 13);
    else text(g, LABEL[id], RectF(r.X, r.Y, r.Width - 46, r.Height), id == B_MIRROR ? T.text : T.muted, id == B_MIRROR ? 14.f : 13.f, StringAlignmentFar);
    const RectF s(stacked ? r.X + r.Width / 2 - 20 : r.GetRight() - 40, stacked ? r.Y + 21 : r.Y + 4, 40, 22);
    GraphicsPath p; roundPath(p, s, 21.9f);
    SolidBrush track(on ? T.ink : hot == id ? T.hover : T.surface), knob(on ? T.onInk : T.muted);
    Pen edge(on ? T.ink : T.muted, 1.5f);
    g.FillPath(&track, &p); g.DrawPath(&edge, &p);
    g.FillEllipse(&knob, on ? s.GetRight() - 18 : s.X + 4, s.Y + 4, 14.f, 14.f);
    if (showFocus && focusId == id) ring(g, r);
}
static std::wstring pitchText() {
    static const wchar_t* N[] = {L"C", L"C\u266F", L"D", L"D\u266F", L"E", L"F", L"F\u266F", L"G", L"G\u266F", L"A", L"A\u266F", L"B"};
    const int n = (int)lround(note), cents = (int)lround((note - n) * 100);
    wchar_t s[64], c[16] = L"";
    if (cents) swprintf(c, 16, L" %+d\u00A2", cents);
    swprintf(s, 64, L"%ls%d%ls, %.0f Hz", N[n % 12], n / 12 - 1, c, noteFreq(note));
    return s;
}
static double sliderPos(int id) { return id == S_VOLUME ? volume : (note - NOTE_LO) / (NOTE_HI - NOTE_LO); }
static void slider(Graphics& g, int id) {
    const RectF r = R[id];
    const bool on = enabled(id);
    const Color ink = on ? T.ink : T.off;
    const float hx = id == S_PITCH ? R[B_DOWN].X : r.X, hy = r.Y - 30;
    text(g, LABEL[id], RectF(hx, hy, 80, 22), on ? T.muted : T.off, 14, StringAlignmentNear);
    text(g, id == S_VOLUME ? std::to_wstring((int)lround(volume * 100)) + L"%" : pitchText(),
         RectF(hx + (id == S_PITCH ? 44 : 60), hy, 190, 22), on ? T.text : T.off, 14, StringAlignmentNear, FontStyleBold);
    const float a = r.X + 9, len = r.Width - 18, y = r.Y + 16, x = a + len * (float)sliderPos(id);
    if (id == S_PITCH) { Pen t(T.edge, 1); for (int i = 0; i <= 9; i++) g.DrawLine(&t, a + len * i / 9, y - 8, a + len * i / 9, y + 8); }
    Pen base(T.edge, 4), fill(ink, 4);
    base.SetStartCap(LineCapRound); base.SetEndCap(LineCapRound); fill.SetStartCap(LineCapRound);
    g.DrawLine(&base, a, y, a + len, y);
    if (x > a) g.DrawLine(&fill, a, y, x, y);
    SolidBrush k(on ? T.surface : T.desk); Pen kp(ink, (on && hot == id) || pressed == id ? 3.f : 2.f);
    g.FillEllipse(&k, x - 8, y - 8, 16.f, 16.f);
    g.DrawEllipse(&kp, x - 8, y - 8, 16.f, 16.f);
    if (showFocus && focusId == id) ring(g, r);
}
static void drawPaper(Graphics& g) {
    GraphicsPath p; roundPath(p, paper, 10);
    SolidBrush sheet(T.sheet); g.FillPath(&sheet, &p);
    GraphicsState st = g.Save();
    g.SetClip(&p);
    const float mid = cycle.Y + cycle.Height / 2, amp = cycle.Height / 2;
    Pen thin(T.grid, 1), strong(T.axis, 1);
    const float cell = cycle.Width / 32;
    for (float x = cycle.X - 4 * cell; x < paper.GetRight(); x += cell) g.DrawLine(&thin, x, paper.Y, x, paper.GetBottom());
    for (int i = -9; i <= 9; i++) g.DrawLine(&thin, paper.X, mid + amp * i / 8, paper.GetRight(), mid + amp * i / 8);
    g.DrawLine(&strong, paper.X, mid, paper.GetRight(), mid);
    g.DrawLine(&strong, cycle.X, paper.Y, cycle.X, paper.GetBottom());
    g.DrawLine(&strong, cycle.GetRight(), paper.Y, cycle.GetRight(), paper.GetBottom());

    if (mirror && picked) {
        Pen fold(layerColor(layers[active].id), 1.5f);
        fold.SetDashStyle(DashStyleDash);
        for (int k = 0; k < layers[active].repeat; k++) {
            const float fx = cycle.X + cycle.Width * (k + 0.5f) / layers[active].repeat;
            g.DrawLine(&fold, fx, paper.Y, fx, paper.GetBottom());
        }
    }
    const Layer& mine = layers[active];
    const bool inside = hot == PAPER && !pressed && picked;
    if ((inside || pressed == PAPER) && tool != DRAW) {
        const bool nudging = tool == NUDGE && pressed == PAPER;
        const float unit = cycle.Width / (WAVE_N * mine.repeat);
        const float hw = unit * (float)(nudging ? nudgeReach() : radius());
        const double u = std::clamp((mouseX - cycle.X) / cycle.Width, 0.f, 1.f) * WAVE_N * mine.repeat;
        const float at = unit * (float)(nudging ? nudgeX : u == WAVE_N * mine.repeat ? WAVE_N : fmod(u, WAVE_N));
        GraphicsPath bands(FillModeWinding);          // one shape, so overlaps don't darken
        for (int k = 0; k < mine.repeat; k++) {
            const float cell = cycle.X + unit * WAVE_N * k;
            bands.AddRectangle(RectF(cell + at - hw, paper.Y, 2 * hw, paper.Height));
            if (mirror) bands.AddRectangle(RectF(cell + unit * WAVE_N - at - hw, paper.Y, 2 * hw, paper.Height));
        }
        SolidBrush band(layerColor(mine.id, 28));
        g.FillPath(&band, &bands);
    }
    std::vector<PointF> pts(WAVE_N + 1);
    auto line = [&](const Wave& w, int repeat, int copy, const Color& c, float width, bool dashed = false) {
        for (int i = 0; i <= WAVE_N; i++)
            pts[i] = PointF(cycle.X + cycle.Width * (copy + (float)i / WAVE_N), mid - amp * w[(i * repeat) & (WAVE_N - 1)]);
        Pen ink(c, width);
        if (dashed) ink.SetDashStyle(DashStyleDash);
        ink.SetLineJoin(LineJoinRound); ink.SetStartCap(LineCapRound); ink.SetEndCap(LineCapRound);
        g.DrawLines(&ink, pts.data(), WAVE_N + 1);
    };
    if (!allBlank()) {
        const bool mixed = layers.size() > 1 || mine.level < 1 || mine.repeat > 1 || !mine.on || mixGain != 1;
        for (int k = 0; k < (int)layers.size(); k++)
            if ((k != active || !picked) && layers[k].on && !isBlank(layers[k].w)) line(layers[k].w, layers[k].repeat, 0, layerColor(layers[k].id, picked ? 170 : 130), 1.5f);
        if (mixed)
            for (int copy = -1; copy <= 1; copy++) line(master, 1, copy, Color(copy ? 70 : 255, T.text.GetR(), T.text.GetG(), T.text.GetB()), copy ? 2.f : picked ? 3.f : 4.5f);
        if (picked && !blank())
            for (int copy = mixed ? 0 : -1; copy <= (mixed ? 0 : 1); copy++) line(wave, mine.repeat, copy, layerColor(mine.id, copy ? 80 : mine.on ? 255 : 170), copy ? 2.f : !mine.on ? 1.5f : mixed ? 2.5f : 3.f, !mine.on);
        if (mixed) {
            SolidBrush bg(T.sheet);
            g.FillRectangle(&bg, paper.X + 8, paper.Y + 7, 110.f, 22.f);
            Pen key(T.text, 3);
            g.DrawLine(&key, paper.X + 14, paper.Y + 18, paper.X + 34, paper.Y + 18);
            text(g, L"Combined", RectF(paper.X + 40, paper.Y + 7, 80, 22), T.text, 13, StringAlignmentNear);
        }
    } else if (pressed != PAPER) {
        SolidBrush bg(T.sheet);
        g.FillRectangle(&bg, paper.X + paper.Width / 2 - 190, mid - 34, 380.f, 68.f);
        if (blinks % 2 == 0) {
            text(g, L"Draw one wave here", RectF(paper.X, mid - 32, paper.Width, 36), blinks ? T.ink : T.text, 22, StringAlignmentCenter, FontStyleBold);
            text(g, L"It repeats to make the tone. Or start from a shape below.", RectF(paper.X, mid + 4, paper.Width, 24), T.muted);
        }
    }
    g.Restore(st);
    Pen e(T.edge, 1); g.DrawPath(&e, &p);
}
static void drawLayers(Graphics& g) {
    if (!layersOpen) return;
    Pen rule(T.edge, 1);
    GraphicsPath frame; roundPath(frame, layerBox, 12);
    g.DrawPath(&rule, &frame);
    GraphicsState st = g.Save();
    g.SetClip(RectF(listBox.X - 1, listBox.Y - 1, listBox.Width + 2, listBox.Height + 2));
    for (int k = 0; k < (int)layers.size(); k++) {
        const Layer& l = layers[k];
        const int id = LAYER0 + PARTS * k;
        const bool sel = picked && k == active;
        const Color c = layerColor(l.id);
        const RectF row = layerRect(k, ROW);
        RectF card = row; card.Inflate(-1, -1);
        GraphicsPath p; roundPath(p, card, 12);
        SolidBrush fill(sel ? T.surface : isLayer(hot) && layerOf(hot) == k ? T.hover : T.desk);
        Pen edge(sel ? c : T.edge, sel ? 2.f : 1.f);
        g.FillPath(&fill, &p); g.DrawPath(&edge, &p);
        const RectF pw = layerRect(k, POWER), sw(pw.X + 4, pw.Y + 6, 28, 16);
        GraphicsPath tp; roundPath(tp, sw, 15.9f);
        SolidBrush track(l.on ? c : hot == id + POWER ? T.hover : T.surface), dot(l.on ? T.surface : T.muted);
        Pen te(l.on ? c : T.muted, 1.5f);
        g.FillPath(&track, &tp); g.DrawPath(&te, &tp);
        g.FillEllipse(&dot, l.on ? sw.GetRight() - 13 : sw.X + 3, sw.Y + 3, 10.f, 10.f);
        if (showFocus && focusId == id + POWER) ring(g, sw);
        text(g, L"Layer " + std::to_wstring(l.id + 1), RectF(row.X + 42, row.Y + 6, 64, 26), l.on ? T.text : T.off, 13, StringAlignmentNear, sel ? FontStyleBold : FontStyleRegular);
        for (int part = FEWER; part <= MOREREP; part++) {
            const RectF b = layerRect(k, part);
            const bool on = enabled(id + part);
            GraphicsPath bp; roundPath(bp, b, 8);
            SolidBrush bf(on && hot == id + part ? T.hover : on ? T.surface : T.desk), ib(on ? T.text : T.off);
            Pen be(T.edge, 1);
            g.FillPath(&bf, &bp); g.DrawPath(&be, &bp);
            const float cx = b.X + 13, cy = b.Y + 13;
            g.FillRectangle(&ib, cx - 5, cy - 1, 10.f, 2.f);
            if (part == MOREREP) g.FillRectangle(&ib, cx - 1, cy - 5, 2.f, 10.f);
            if (showFocus && focusId == id + part) ring(g, b);
        }
        text(g, L"\u00D7" + std::to_wstring(l.repeat), RectF(layerRect(k, FEWER).GetRight() - 2, row.Y + 6, 36, 26), l.on ? T.text : T.off, 13, StringAlignmentCenter, FontStyleBold);
        const RectF t = layerRect(k, LEVEL);
        const float a = t.X + 9, len = t.Width - 18, y = t.Y + 12, x = a + len * (float)l.level;
        const Color lc = l.on ? c : T.off;
        Pen base(T.edge, 4), full(lc, 4);
        base.SetStartCap(LineCapRound); base.SetEndCap(LineCapRound); full.SetStartCap(LineCapRound);
        g.DrawLine(&base, a, y, a + len, y);
        if (x > a) g.DrawLine(&full, a, y, x, y);
        SolidBrush knob(T.surface); Pen kp(lc, hot == id + LEVEL || pressed == id + LEVEL ? 3.f : 2.f);
        g.FillEllipse(&knob, x - 7, y - 7, 14.f, 14.f); g.DrawEllipse(&kp, x - 7, y - 7, 14.f, 14.f);
        if (showFocus && focusId == id + LEVEL) ring(g, RectF(t.X + 2, t.Y + 2, t.Width - 4, t.Height - 4));
        if (showFocus && focusId == id) { RectF in = row; in.Inflate(-5, -5); ring(g, in); }
    }
    if (listExtra() > 0) {
        const float total = listBox.Height + listExtra(), h = max(24.f, listBox.Height * listBox.Height / total);
        const float y = listBox.Y + (listBox.Height - h) * listScroll / listExtra();
        GraphicsPath p; roundPath(p, RectF(listBox.GetRight() - 7, y, 6, h), 5.9f);
        SolidBrush b(hot == SCROLLER || pressed == SCROLLER ? T.muted : T.edge);
        g.FillPath(&b, &p);
    }
    g.Restore(st);
}
static void ringKeyPath(GraphicsPath& p, int k) {
    auto box = [](float part) { const float q = ringR * part; return RectF(ringMid.X - q, ringMid.Y - q, 2 * q, 2 * q); };
    if (k == 12) { p.AddEllipse(box(HUB)); return; }
    const float a = k * 30.f - 90, b = a + 30;        // this key's slot on the rim, in GDI+ angles
    p.AddArc(box(1), a, 30);
    if (isBlack(k)) p.AddArc(box(RIM), b, -30);
    else {
        const int n = (int)(std::find(NATURAL, NATURAL + 7, k) - NATURAL);
        const float in0 = n * 360 / 7.f - 90, in1 = (n + 1) * 360 / 7.f - 90;
        // Next to a sharp the edge steps around it; between two naturals it runs straight.
        if (k != 4 && k != 11) p.AddArc(box(RIM), b, in1 - b);
        p.AddArc(box(HUB), in1, in0 - in1);
        if (k != 0 && k != 5) p.AddArc(box(RIM), in0, a - in0);
    }
    p.CloseFigure();
}
static void drawPiano(Graphics& g) {
    if (!pianoOpen) return;
    const unsigned held = keysHeld;
    Pen rule(T.edge, 1);
    g.DrawLine(&rule, 20.f, ruleY, W - 20, ruleY);
    for (const RectF& b : {soundBox, octaveBox}) {
        GraphicsPath p; roundPath(p, b, 12);
        g.DrawPath(&rule, &p);
    }
    for (int black = 0; black <= 1; black++)
        for (int k = 0; k < KEYS; k++) {
            if (isBlack(k) != !!black) continue;
            const bool down = held >> k & 1;
            RectF r = keyRect[k];
            const Color fill = black ? (down ? Color(255, 4, 6, 10) : dark ? Color(255, 46, 58, 66) : Color(255, 52, 64, 84))
                                     : (down ? Color(255, 150, 166, 162) : dark ? Color(255, 214, 223, 220) : Color(255, 255, 255, 255));
            const Color name = black ? Color(255, 245, 248, 247) : Color(255, 27, 36, 54);
            const Color ghost = black ? Color(165, 245, 248, 247) : Color(down ? 190 : 135, 27, 36, 54);
            GraphicsPath p;
            float noteSize = 16, charSize = 13;
            if (ring12) {
                ringKeyPath(p, k);
                noteSize = max(11.f, ringR * 0.122f); charSize = max(9.f, ringR * 0.1f);
                const float turn = (k + 0.5f) * (float)TAU / 12, at = k == 12 ? 0 : ringR * (1 + RIM) / 2;
                const float cx = ringMid.X + at * sinf(turn), cy = ringMid.Y - at * cosf(turn);
                // Places the two lines of text around the middle of the pad.
                r = RectF(cx - 30, 0, 60, cy + (noteSize + charSize) * 0.6f + 10);
            } else {                                  // rounded at the bottom only
                const float d = 12;
                p.AddLine(r.X, r.Y, r.GetRight(), r.Y);
                p.AddArc(r.GetRight() - d, r.GetBottom() - d, d, d, 0, 90);
                p.AddArc(r.X, r.GetBottom() - d, d, d, 90, 90);
                p.CloseFigure();
            }
            SolidBrush b(fill); Pen e(black ? Color(255, 14, 19, 28) : Color(255, 120, 138, 134), 1);
            g.FillPath(&b, &p); g.DrawPath(&e, &p);
            const float push = down ? 2.f : 0.f;
            text(g, std::wstring(1, KEY_CHAR[k]), RectF(r.X, r.GetBottom() - (ring12 ? 20 + noteSize * 1.2f + charSize * 0.6f : 50) + push, r.Width, 20), ghost, charSize);
            text(g, KEY_NOTE[k], RectF(r.X, r.GetBottom() - (ring12 ? 10 + noteSize * 0.6f + 12 : 32) + push, r.Width, 24), name, noteSize, StringAlignmentCenter, FontStyleBold);
        }
    wchar_t secs[16];
    swprintf(secs, 16, L"%g s", SUSTAIN[sustain]);
    text(g, L"Sustain", RectF(sustainLabel.X, sustainLabel.Y + 2, sustainLabel.Width, 20), struck ? T.muted : T.off, 13);
    text(g, secs, RectF(sustainLabel.X, sustainLabel.Y + 21, sustainLabel.Width, 22), struck ? T.text : T.off, 16, StringAlignmentCenter, FontStyleBold);
    text(g, L"Octave", RectF(octaveLabel.X, octaveLabel.Y + 2, octaveLabel.Width, 20), T.muted, 13);
    text(g, std::to_wstring(octave), RectF(octaveLabel.X, octaveLabel.Y + 21, octaveLabel.Width, 22), T.text, 16, StringAlignmentCenter, FontStyleBold);
}
static void paint(HDC dc) {
    RECT c; GetClientRect(hwnd, &c);
    if (!c.right || !c.bottom) return;
    Bitmap bmp(c.right, c.bottom, PixelFormat32bppPARGB);
    Graphics g(&bmp);
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetPixelOffsetMode(PixelOffsetModeHalf);
    g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
    g.Clear(T.desk);
    g.ScaleTransform(scale, scale);
    drawPaper(g);
    for (int i = B_DRAW; i < S_VOLUME; i++) if (i != B_THEME && i != B_MIRROR && i != B_RING) button(g, i);
    toggleSwitch(g, B_THEME, dark);
    toggleSwitch(g, B_MIRROR, mirror);
    toggleSwitch(g, B_RING, ring12);
    slider(g, S_VOLUME); slider(g, S_PITCH);
    drawLayers(g);
    drawPiano(g);
    const RectF s = R[B_SINE];
    text(g, L"Start from", RectF(20, s.Y, 80, s.Height), T.muted, 13, StringAlignmentNear);
    static const wchar_t* HELP[] = {L"Drag to draw the line.", L"Drag up, down or sideways to bend. Scroll to resize.",
        L"Drag across to soften corners. Scroll to resize.",
        L"Drag across to make the wave more triangular. Scroll to resize.", L"Drag across to flatten the wave. Scroll to resize."};
    text(g, L"Amplitude", RectF(R[B_REVERSE].GetRight(), s.Y, R[B_LESS].X - 8 - R[B_REVERSE].GetRight(), s.Height), T.muted, 13, StringAlignmentFar);
    const int part = isLayer(hot) ? partOf(hot) : -1;
    text(g, part == LEVEL ? L"How much this layer adds to the combined wave." :
            part == FEWER || part == MOREREP ? L"How many times this layer repeats across the wave." :
            part == POWER ? L"Turn this layer on or off without losing it." :
            hot == LAYERBOX && layers.size() > 1 && picked ? L"Click an empty spot to deselect and see the combined wave." :
            part == ROW ? L"Click to edit this layer. The tools only change the selected one." :
            hot == B_ADD ? L"Layers play together, each keeping its own sound." :
            hot == B_MULTIPLY ? L"Layers shape the first one's volume. Metallic, bell-like." :
            hot == B_BEND ? L"Layers push the first one's timing back and forth (FM)." :
            hot == B_FIT ? (picked ? L"Fill the space with this layer and the combined wave." : L"Fill the space with the combined wave.") :
            !picked ? L"Showing the combined wave." : HELP[tool],
         RectF(124, 62, 420, 26), T.muted, 13, StringAlignmentNear);
    std::wstring note;
    if (!problem.empty()) note = problem;
    else if (!picked) note = L"No layer is selected. Click one to edit it.";
    else if (!allBlank() && bank->silent) {
        const bool heard = std::any_of(layers.begin(), layers.end(), [](const Layer& l) { return l.on && l.level > 0 && !isBlank(l.w); });
        note = heard ? L"The combined wave is flat, so it makes no sound." : L"No drawn layer is on and turned up, so there's no sound.";
    }
    else if (!allBlank() && blank()) note = L"Layer " + std::to_wstring(layers[active].id + 1) + L" is empty. Draw on it, or start from a shape.";
    else if (!layers[active].on) note = L"Layer " + std::to_wstring(layers[active].id + 1) + L" is off. You can still edit it.";
    else if (mixMode != ADD) {
        int first = -1, others = 0;
        for (const Layer& l : layers) if (l.on && !isBlank(l.w)) { if (first < 0) first = l.id + 1; else others++; }
        const std::wstring base = L"Layer " + std::to_wstring(first);
        if (others) note = base + (mixMode == MULTIPLY ? L" is the sound; the others multiply it." : L" is the sound; the others bend it.");
        else note = L"Add a second layer to hear this mode.";
    }
    const bool calling = !picked && problem.empty() && blinks;      // someone tried to draw
    if (!(calling && blinks % 2)) text(g, note, RectF(540, 62, W - 560, 26), calling ? T.ink : problem.empty() ? T.muted : T.red, 13, StringAlignmentFar);
    Graphics out(dc);
    out.DrawImage(&bmp, 0, 0, c.right, c.bottom);
}

// ---------- input ----------
static void setSlider(int id, double p) {
    p = std::clamp(p, 0.0, 1.0);
    if (id == S_VOLUME) volume = p; else note = NOTE_LO + p * (NOTE_HI - NOTE_LO);
    pushParams();
}
static void setLevel(int k, double v) {
    layers[k].level = std::clamp(v, 0.0, 1.0);
    waveChanged();
}
static void bump(int id, int dir) {
    if (isLayer(id)) {
        const Doc before = now();
        const int k = layerOf(id);
        setLevel(k, (lround(layers[k].level * 20) + dir) / 20.0);
        rememberDoc(before);
        return;
    }
    if (id == S_VOLUME) volume = std::clamp((lround(volume * 20) + dir) / 20.0, 0.0, 1.0);
    else note = std::clamp(dir > 0 ? floor(note + 1.001) : ceil(note - 1.001), NOTE_LO, NOTE_HI);
    pushParams();
}
// Makes the window bigger when a section opens, and smaller again when it closes.
static void growWindow(bool open, float amount, bool sideways, int& added) {
    if (IsZoomed(hwnd)) { added = 0; layout(); return; }
    RECT w; GetWindowRect(hwnd, &w);
    MONITORINFO mi = {sizeof mi};
    GetMonitorInfoW(MonitorFromWindow(hwnd, MONITOR_DEFAULTTONEAREST), &mi);
    int size = sideways ? w.right - w.left : w.bottom - w.top, start = sideways ? w.left : w.top;
    const int lo = sideways ? mi.rcWork.left : mi.rcWork.top, hi = sideways ? mi.rcWork.right : mi.rcWork.bottom;
    if (open) {
        const int now = max(size, min(size + (int)lround(amount * scale), hi - lo));
        added = now - size;
        size = now;
        if (added && start + size > hi) start = max(lo, hi - size);
    } else size -= added;
    if (sideways) SetWindowPos(hwnd, nullptr, start, w.top, size, w.bottom - w.top, SWP_NOZORDER | SWP_NOACTIVATE);
    else SetWindowPos(hwnd, nullptr, w.left, start, w.right - w.left, size, SWP_NOZORDER | SWP_NOACTIVATE);
    layout();
}
static void toggleLayers() {
    static int added = 0;
    layersOpen = !layersOpen;
    growWindow(layersOpen, PANEL_W, true, added);
    reveal(active);
}
static int pianoAdded = 0;                            // how much taller the keyboard made the window
static void togglePiano() {
    typedKeys = 0; mouseKey = -1;
    updateKeys();
    pianoOpen = !pianoOpen;
    if (pianoOpen) {
        struck = true;                                // opens ready to play as a piano
        ensureAudio();                                // keep sound ready, so the first key is quick
    }
    growWindow(pianoOpen, ring12 ? RING_H : PIANO_H, false, pianoAdded);
}
static void toggleRing() {
    typedKeys = 0; mouseKey = -1;
    updateKeys();
    ring12 = !ring12;
    const DWORD v = ring12;
    RegSetKeyValueW(HKEY_CURRENT_USER, SETTINGS, L"CircularKeys", REG_DWORD, &v, sizeof v);
    int change = max(0, pianoAdded - (int)lround(PIANO_H * scale));
    if (ring12) { growWindow(true, RING_H - PIANO_H, false, change); pianoAdded += change; }
    else { pianoAdded -= change; growWindow(false, 0, false, change); }
}
static void openFile(const std::wstring* path) {      // nothing given: ask
    if (path) openPath(*path); else openDialog();
    if (layers.size() > 1 && !layersOpen) toggleLayers();
}
static void act(int id) {
    if (!enabled(id)) return;
    if (isLayer(id)) {
        const int k = layerOf(id), part = partOf(id);
        if (part == ROW) { selectLayer(k); reveal(k); }
        if (part == POWER) {
            const Doc before = now();
            layers[k].on = !layers[k].on;
            waveChanged();
            if (pressed != id) rememberDoc(before);
        }
        if (part == FEWER || part == MOREREP) {
            const Doc before = now();
            layers[k].repeat += part == MOREREP ? 1 : -1;
            waveChanged();
            if (pressed != id) rememberDoc(before);   // a held button is one undo step
        }
        return;
    }
    if (id >= B_ADD && id <= B_BEND) { setMode((MixMode)(id - B_ADD)); return; }
    if (id == B_ADDLAYER) { addLayer(); reveal(active); return; }
    if (id == B_REMOVELAYER) { removeLayer(); reveal(active); if (allBlank()) stopTone(); return; }
    if (id >= B_DRAW && id <= B_ERASE) tool = id - B_DRAW;
    else if (id >= B_SINE && id <= B_SAW) loadShape(id - B_SINE);
    else if (id == B_UNDO) { step(undoList, redoList); reveal(active); }
    else if (id == B_REDO) { step(redoList, undoList); reveal(active); }
    else if (id == B_DELETE) deleteWave();
    else if (id == B_PLAY) { if (!nudgeToDraw()) startTone(); }
    else if (id == B_STOP) stopTone();
    else if (id == B_THEME) toggleTheme();
    else if (id == B_MIRROR) mirror = !mirror;
    else if (id == B_REVERSE) reverseWave();
    else if (id == B_FIT) fitWave();
    else if (id == B_LESS || id == B_MORE) {
        const Wave before = wave;
        scaleWave(id == B_MORE ? 1 : -1);
        if (pressed != id) remember(before);      // a held button is one undo step, saved on release
    }
    else if (id == B_PIANO) togglePiano();
    else if (id == B_HORN) struck = false;
    else if (id == B_STRUCK) struck = true;
    else if (id == B_RING) toggleRing();
    else if (id == B_SUSUP) sustain++;
    else if (id == B_SUSDOWN) sustain--;
    else if (id == B_OCTUP) octave++;
    else if (id == B_OCTDOWN) octave--;
    else if (id == B_OPEN) openFile(nullptr);
    else if (id == B_LAYERS) toggleLayers();
    else if (id == B_SAVE) save(false);
    else if (id == B_SAVEAS) save(true);
    else if (id == B_VRESET) { volume = VOLUME_DEFAULT; pushParams(); }
    else if (id == B_PRESET) { note = NOTE_DEFAULT; pushParams(); }
    else if (id == B_DOWN) bump(S_PITCH, -1);
    else if (id == B_UP) bump(S_PITCH, 1);
}
static double sampleAt(float x) { return (x - cycle.X) / cycle.Width * WAVE_N; }
static double heightAt(float y) { return (cycle.Y + cycle.Height / 2 - y) / (cycle.Height / 2); }
static void dragSlider(float x) { setSlider(pressed, (x - R[pressed].X - 9) / (R[pressed].Width - 18)); }
static bool repeats(int id) { return id == B_DOWN || id == B_UP || id == B_LESS || id == B_MORE || (isLayer(id) && (partOf(id) == FEWER || partOf(id) == MOREREP)); }
static Doc docStart;                                  // everything as it was when a layer control was pressed
static void dragLevel(float x) { const RectF t = layerRect(layerOf(pressed), LEVEL); setLevel(layerOf(pressed), (x - t.X - 9) / (t.Width - 18)); }
static void dragScroll(float y) {
    const float h = max(24.f, listBox.Height * listBox.Height / (listBox.Height + listExtra()));
    if (listBox.Height > h) scrollTo((y - listBox.Y - h / 2) / (listBox.Height - h) * listExtra());
}
static void endStroke() {
    mouseKey = -1;
    updateKeys();
    if (pressed == PAPER || pressed == B_LESS || pressed == B_MORE) remember(strokeStart);
    if (isLayer(pressed) && partOf(pressed) != ROW) rememberDoc(docStart);
    pressed = NONE;
}

static LRESULT CALLBACK proc(HWND h, UINT m, WPARAM w, LPARAM l) {
    const float x = GET_X_LPARAM(l) / scale, y = GET_Y_LPARAM(l) / scale;
    switch (m) {
    case WM_CREATE:
        hwnd = h;
        scale = GetDpiForWindow(h) / 96.f;
        layout();
        return 0;
    case WM_SIZE: layout(); reveal(active); InvalidateRect(h, nullptr, FALSE); return 0;
    case WM_DPICHANGED: {
        scale = HIWORD(w) / 96.f;
        const RECT* r = (RECT*)l;
        SetWindowPos(h, nullptr, r->left, r->top, r->right - r->left, r->bottom - r->top, SWP_NOZORDER | SWP_NOACTIVATE);
        layout(); InvalidateRect(h, nullptr, FALSE);
        return 0;
    }
    case WM_GETMINMAXINFO: {
        const UINT d = GetDpiForWindow(h);
        RECT r = {0, 0, MulDiv(980, d, 96), MulDiv(pianoOpen ? (int)(ABOVE_MIN + PIANO_H) : 480, d, 96)};
        AdjustWindowRectExForDpi(&r, WS_OVERLAPPEDWINDOW, FALSE, 0, d);
        ((MINMAXINFO*)l)->ptMinTrackSize = {r.right - r.left, r.bottom - r.top};
        return 0;
    }
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: {
        updateTitle();
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps);
        paint(dc); EndPaint(h, &ps);
        return 0;
    }
    case WM_SETCURSOR:
        if (LOWORD(l) == HTCLIENT) {
            const bool edit = picked && (hot == PAPER || pressed == PAPER);
            const bool link = hot == PIANO || (isLayer(hot) && enabled(hot)) || (hot > NONE && hot < ID_COUNT && enabled(hot));
            SetCursor(LoadCursorW(nullptr, edit ? (tool != NUDGE ? IDC_CROSS : pressed != PAPER || nudgeAxis == UNDECIDED ? IDC_SIZEALL : nudgeAxis == HORIZONTAL ? IDC_SIZEWE : IDC_SIZENS) : link ? IDC_HAND : IDC_ARROW));
            return TRUE;
        }
        break;
    case WM_LBUTTONDOWN:
        SetCapture(h);
        showFocus = false;
        mouseX = x; mouseY = y;
        pressed = hit(x, y);
        if ((pressed == S_VOLUME || pressed == S_PITCH) && !enabled(pressed)) pressed = NONE;
        if (pressed && pressed < ID_COUNT) focusId = pressed;
        if (pressed == PAPER && !picked) {            // nothing to draw on: say so, and show where to choose
            pressed = NONE;
            if (!layersOpen) toggleLayers();
            startBlink();
        }
        if (pressed == LAYERBOX) deselect();
        if (pressed == PAPER) {
            strokeStart = wave;
            if (tool == SHARPEN) beginSharpen();
            lastU = alongRepeats(sampleAt(x) * layers[active].repeat);
            lastX = fmod(lastU, WAVE_N);
            lastY = std::clamp(heightAt(y), -1.0, 1.0);
            if (tool == NUDGE) {
                nudgeAxis = UNDECIDED;
                nudgeX = lastX; nudgeY = heightAt(y); nudgeDx = nudgeDy = 0;
                pressX = x; pressY = y;
            } else strokeTo(lastU, lastY);
        } else if (isLayer(pressed)) {
            focusId = pressed;
            docStart = now();
            if (partOf(pressed) == LEVEL) dragLevel(x);
            else { act(pressed); if (repeats(pressed)) SetTimer(h, 1, 400, nullptr); }
        } else if (pressed == SCROLLER) dragScroll(y);
        else if (pressed == PIANO) { mouseKey = keyAt(x, y); updateKeys(); }
        else if (pressed == S_VOLUME || pressed == S_PITCH) dragSlider(x);
        else if (repeats(pressed)) { strokeStart = wave; act(pressed); SetTimer(h, 1, 400, nullptr); }
        InvalidateRect(h, nullptr, FALSE);
        return 0;
    case WM_MOUSEMOVE: {
        TRACKMOUSEEVENT t = {sizeof t, TME_LEAVE, h, 0}; TrackMouseEvent(&t);
        mouseX = x; mouseY = y;
        const int was = hot;
        hot = hit(x, y);
        if (pressed == PAPER && tool == NUDGE) {
            const float dx = fabsf(x - pressX), dy = fabsf(y - pressY);
            if (nudgeAxis == UNDECIDED && max(dx, dy) >= 5) nudgeAxis = dx > dy ? HORIZONTAL : VERTICAL;
            nudgeDx = (x - pressX) / cycle.Width * WAVE_N * layers[active].repeat;
            nudgeDy = heightAt(y) - nudgeY;
            nudge();
        }
        else if (pressed == PAPER) strokeTo(sampleAt(x) * layers[active].repeat, heightAt(y));
        else if (isLayer(pressed)) { if (partOf(pressed) == LEVEL) dragLevel(x); }
        else if (pressed == SCROLLER) dragScroll(y);
        else if (pressed == PIANO) { mouseKey = keyAt(x, y); updateKeys(); }   // slide along the keys
        else if (pressed == S_VOLUME || pressed == S_PITCH) dragSlider(x);
        if (pressed) SendMessageW(h, WM_SETCURSOR, (WPARAM)h, HTCLIENT);
        if (pressed || hot != was || hot == PAPER) InvalidateRect(h, nullptr, FALSE);
        return 0;
    }
    case WM_MOUSELEAVE: hot = NONE; InvalidateRect(h, nullptr, FALSE); return 0;
    case WM_LBUTTONUP: {
        const int was = pressed;
        endStroke();
        ReleaseCapture();
        if (was && was < S_VOLUME && !repeats(was) && hit(x, y) == was) act(was);
        InvalidateRect(h, nullptr, FALSE);
        return 0;
    }
    case WM_TIMER:
        if (w == BLINK_TIMER) {
            if (--blinks <= 0) { blinks = 0; KillTimer(h, BLINK_TIMER); }
            InvalidateRect(h, nullptr, FALSE);
            return 0;
        }
        // + or - held down
        if (repeats(pressed)) {
            if (hot == pressed) act(pressed);
            SetTimer(h, 1, 110, nullptr);
            InvalidateRect(h, nullptr, FALSE);
        } else KillTimer(h, 1);
        return 0;
    case WM_CAPTURECHANGED: endStroke(); InvalidateRect(h, nullptr, FALSE); return 0;
    case WM_MOUSEWHEEL:
        if (listBox.Contains(mouseX, mouseY) && pressed != PAPER) { scrollTo(listScroll - GET_WHEEL_DELTA_WPARAM(w) / 120.f * ROW_STEP); hot = hit(mouseX, mouseY); }
        else if (hot == S_VOLUME || hot == S_PITCH) { if (enabled(hot)) bump(hot, GET_WHEEL_DELTA_WPARAM(w) > 0 ? 1 : -1); }
        else if (hot == PAPER || pressed == PAPER) {
            resizeBrush(GET_WHEEL_DELTA_WPARAM(w) / 120.0);
            if (pressed == PAPER && tool == NUDGE) nudge();
        }
        InvalidateRect(h, nullptr, FALSE);
        return 0;
    case WM_KEYUP:
        if (const wchar_t* c = w >= 'A' && w <= 'Z' ? wcschr(KEY_CHAR, (wchar_t)w) : nullptr) {
            typedKeys &= ~(1u << (c - KEY_CHAR));
            updateKeys();
        }
        return 0;
    case WM_KILLFOCUS:                        // we won't hear about keys let go elsewhere
        typedKeys = 0;
        updateKeys();
        return 0;
    case WM_KEYDOWN: {
        if (pianoOpen && GetKeyState(VK_CONTROL) >= 0)
            if (const wchar_t* c = w >= 'A' && w <= 'Z' ? wcschr(KEY_CHAR, (wchar_t)w) : nullptr) {
                if (!(l & (1 << 30))) { typedKeys |= 1u << (c - KEY_CHAR); updateKeys(); }
                return 0;
            }
        if (pressed) return 0;
        const bool ctrl = GetKeyState(VK_CONTROL) < 0, shift = GetKeyState(VK_SHIFT) < 0;
        const bool again = l & (1 << 30);
        if (w == VK_SPACE) { if (!again) act(playing ? B_STOP : B_PLAY); }
        else if (w == VK_DELETE) act(B_DELETE);
        else if (ctrl && w == 'Z') act(shift ? B_REDO : B_UNDO);
        else if (ctrl && w == 'Y') act(B_REDO);
        else if (ctrl && w == 'O') act(B_OPEN);
        else if (ctrl && w == 'S') act(shift ? B_SAVEAS : B_SAVE);
        else if (w == VK_TAB) {
            showFocus = true;
            std::vector<int> order;
            for (int i = 1; i < ID_COUNT; i++) if (enabled(i)) order.push_back(i);
            for (int i = 0; i < PARTS * (int)layers.size(); i++) if (enabled(LAYER0 + i)) order.push_back(LAYER0 + i);
            const int n = (int)order.size(), at = (int)(std::find(order.begin(), order.end(), focusId) - order.begin());
            focusId = at == n ? order[shift ? n - 1 : 0] : order[(at + (shift ? n - 1 : 1)) % n];
            if (isLayer(focusId)) reveal(layerOf(focusId));
        }
        else if (w == VK_RETURN) { if (!again && focusId && (focusId < S_VOLUME || (isLayer(focusId) && partOf(focusId) != LEVEL))) act(focusId); }
        else if (w == VK_ESCAPE) deselect();
        else if (layersOpen && (w == VK_PRIOR || w == VK_NEXT)) { selectLayer(active + (w == VK_NEXT ? 1 : -1)); reveal(active); }
        else if ((w == VK_LEFT || w == VK_DOWN) && (focusId == S_VOLUME || focusId == S_PITCH || (isLayer(focusId) && partOf(focusId) == LEVEL)) && enabled(focusId)) bump(focusId, -1);
        else if ((w == VK_RIGHT || w == VK_UP) && (focusId == S_VOLUME || focusId == S_PITCH || (isLayer(focusId) && partOf(focusId) == LEVEL)) && enabled(focusId)) bump(focusId, 1);
        else return 0;
        InvalidateRect(h, nullptr, FALSE);
        return 0;
    }
    case WM_AUDIO_FAILED:
        problem = L"No sound output. Check your speakers, then press Play.";
        InvalidateRect(h, nullptr, FALSE);
        return 0;
    case WM_CLOSE:
        if (okToDiscard()) DestroyWindow(h);
        return 0;
    case WM_DESTROY:
        stopTone(); pianoOpen = false; keysHeld = 0; joinAudio();
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(h, m, w, l);
}

int WINAPI wWinMain(HINSTANCE inst, HINSTANCE, PWSTR, int show) {
    InitializeCriticalSection(&lock);
    CoInitializeEx(nullptr, COINIT_APARTMENTTHREADED);
    waveChanged();
    pushParams();
    GdiplusStartupInput in; ULONG_PTR token;
    GdiplusStartup(&token, &in, nullptr);
    WNDCLASSW wc = {};
    wc.lpfnWndProc = proc;
    wc.hInstance = inst;
    wc.lpszClassName = L"WaveSketch";
    wc.hIcon = LoadIconW(inst, MAKEINTRESOURCEW(1));
    wc.hCursor = LoadCursorW(nullptr, IDC_ARROW);
    RegisterClassW(&wc);
    const UINT d = GetDpiForSystem();
    RECT r = {0, 0, MulDiv(1000, d, 96), MulDiv(700, d, 96)};
    AdjustWindowRectExForDpi(&r, WS_OVERLAPPEDWINDOW, FALSE, 0, d);
    RECT room; SystemParametersInfoW(SPI_GETWORKAREA, 0, &room, 0);
    r.right = min(r.right, r.left + room.right - room.left);
    r.bottom = min(r.bottom, r.top + room.bottom - room.top);
    HWND h = CreateWindowExW(0, L"WaveSketch", L"WaveSketch", WS_OVERLAPPEDWINDOW, CW_USEDEFAULT, CW_USEDEFAULT,
                             r.right - r.left, r.bottom - r.top, nullptr, nullptr, inst, nullptr);
    loadSettings();
    ShowWindow(h, show);
    int argc = 0;
    if (LPWSTR* argv = CommandLineToArgvW(GetCommandLineW(), &argc)) {
        if (argc > 1) { const std::wstring p = argv[1]; openFile(&p); }   // "Open with" from File Explorer
        LocalFree(argv);
    }
    MSG msg;
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) { TranslateMessage(&msg); DispatchMessageW(&msg); }
    GdiplusShutdown(token);
    return 0;
}
