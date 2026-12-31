// WaveSketch sound engine: turns one drawn cycle into a steady tone.
#pragma once
#include <algorithm>
#include <cmath>
#include <complex>
#include <memory>
#include <vector>

constexpr int WAVE_N = 2048;      // points in one drawn cycle
constexpr int TABLE_N = 4096;     // the same cycle, resampled finer for playback
constexpr int LEVELS = 11;        // progressively band-limited copies
constexpr double TAU = 6.283185307179586;

inline void fft(std::vector<std::complex<double>>& a, bool inverse) {
    const int n = (int)a.size();
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int len = 2; len <= n; len <<= 1) {
        const double ang = (inverse ? TAU : -TAU) / len;
        const std::complex<double> wl(cos(ang), sin(ang));
        for (int i = 0; i < n; i += len) {
            std::complex<double> w(1);
            for (int k = 0; k < len / 2; k++, w *= wl) {
                auto u = a[i + k], v = a[i + k + len / 2] * w;
                a[i + k] = u + v;
                a[i + k + len / 2] = u - v;
            }
        }
    }
    if (inverse) for (auto& x : a) x /= n;
}

// Copies of the wave with fewer and fewer harmonics, so high notes don't
// produce false (aliased) tones. The constant offset is removed too.
typedef std::vector<std::complex<double>> Spectrum;
struct WaveBank {
    float t[LEVELS][TABLE_N];
    bool silent = true;

    static int harmonics(int level) { return (WAVE_N / 2 - 1) >> level; }

    // Adds one wave, repeated a whole number of times, into a mix. Working by harmonics
    // means repeats too fine to represent are left out instead of turning into false tones.
    static void mixIn(Spectrum& mix, const float* wave, double amount, int repeat) {
        Spectrum w(wave, wave + WAVE_N);
        fft(w, false);
        for (int h = 1; h * repeat < WAVE_N / 2; h++) {
            mix[h * repeat] += w[h] * amount;
            mix[WAVE_N - h * repeat] += w[WAVE_N - h] * amount;
        }
    }
    void build(const float* wave) {
        Spectrum mix(WAVE_N);
        mixIn(mix, wave, 1, 1);
        build(mix);
    }
    void build(const Spectrum& spec) {
        double peak = 0;
        for (int l = 0; l < LEVELS; l++) {
            std::vector<std::complex<double>> s(TABLE_N);
            const double k = (double)TABLE_N / WAVE_N;
            for (int h = 1; h <= harmonics(l); h++) { s[h] = spec[h] * k; s[TABLE_N - h] = spec[WAVE_N - h] * k; }
            fft(s, true);
            for (int i = 0; i < TABLE_N; i++) {
                t[l][i] = (float)s[i].real();
                peak = std::max(peak, std::fabs(s[i].real()));
            }
        }
        silent = peak < 0.004;
        if (peak > 1) for (auto& l : t) for (float& v : l) v = (float)(v / peak);
    }

    static int levelFor(double freq, int rate) {
        // Anything that folds back lands above 20 kHz, out of hearing.
        int l = 0;
        while (l < LEVELS - 1 && harmonics(l) * freq > rate - 20000) l++;
        return l;
    }
};

// How layers are combined.
enum MixMode { ADD, MULTIPLY, BEND };
struct Part { const float* w; double level; int repeat; };

inline double readWave(const float* w, double cycles) {
    const double p = (cycles - std::floor(cycles)) * WAVE_N;
    const int i = (int)p;
    const float a = w[i & (WAVE_N - 1)], b = w[(i + 1) & (WAVE_N - 1)];
    return a + (b - a) * (p - i);
}
// The combined wave at one moment, 0..1 through the cycle. Outside ADD, the first part is
// the sound and the rest change it: MULTIPLY by its volume, BEND by its timing (FM).
inline double combineAt(const std::vector<Part>& parts, MixMode mode, double t) {
    if (parts.empty()) return 0;
    const Part& base = parts[0];
    double sum = 0, volume = 1, shift = 0;
    for (size_t k = 0; k < parts.size(); k++) {
        const Part& p = parts[k];
        if (mode != ADD && k == 0) continue;
        const double v = readWave(p.w, t * p.repeat);
        sum += p.level * v;
        volume *= 1 - p.level + p.level * v;
        shift += 0.75 * p.level * v;          // up to three quarters of a cycle each way
    }
    if (mode == ADD) return sum;
    return base.level * readWave(base.w, t * base.repeat + (mode == BEND ? shift : 0)) * (mode == MULTIPLY ? volume : 1);
}
// Harmonics of the combined wave. MULTIPLY and BEND create new, higher ones, so they are
// worked out on a grid 8 times finer, which keeps those from folding back as false tones.
inline Spectrum combine(const std::vector<Part>& parts, MixMode mode) {
    Spectrum mix(WAVE_N);
    if (mode == ADD || parts.size() < 2) {
        for (const Part& p : parts) WaveBank::mixIn(mix, p.w, p.level, p.repeat);
        return mix;
    }
    const int FINE = WAVE_N * 8;
    Spectrum f(FINE);
    for (int i = 0; i < FINE; i++) f[i] = combineAt(parts, mode, (double)i / FINE);
    fft(f, false);
    for (int h = 1; h < WAVE_N / 2; h++) {
        mix[h] = f[h] / 8.0;
        mix[WAVE_N - h] = f[FINE - h] / 8.0;
    }
    return mix;
}

struct Synth {
    typedef std::shared_ptr<const WaveBank> Bank;
    int rate = 48000;
    Bank bank, nextBank;                      // what is sounding, and what it is fading to
    int level = 0, nextLevel = 0, fadeAt = -1;
    double phase = 0, freq = 0, gain = 0;
    double attack = 1;                        // above 1: the note starts faster

    static float at(const float* t, double p) {
        const int i = (int)p;
        const float f = (float)(p - i);
        const float a = t[(i - 1) & (TABLE_N - 1)], b = t[i & (TABLE_N - 1)],
                    c = t[(i + 1) & (TABLE_N - 1)], d = t[(i + 2) & (TABLE_N - 1)];
        return b + 0.5f * f * (c - a + f * (2 * a - 5 * b + 4 * c - d + f * (3 * (b - c) + d - a)));
    }

    // Edits, pitch and volume all glide, so changing them never clicks.
    // Works for any block size: a fade carries on across blocks.
    void render(float* out, int frames, const Bank& want, double targetFreq, double targetGain) {
        const double k = 96.0 / rate;
        const int fadeLen = rate / 100;
        if (freq <= 0) freq = targetFreq;
        if (!bank) { bank = want; level = WaveBank::levelFor(std::max(freq, targetFreq), rate); }
        for (int i = 0; i < frames; i++) {
            if (fadeAt < 0) {
                const int l = i % 64 ? level : WaveBank::levelFor(std::max(freq, targetFreq), rate);
                if (want != bank || l != level) { nextBank = want; nextLevel = l; fadeAt = 0; }
            }
            freq += (targetFreq - freq) * k;
            gain += (targetGain - gain) * (targetGain > gain ? k * attack : k);
            float v = at(bank->t[level], phase);
            if (fadeAt >= 0) {
                v += (at(nextBank->t[nextLevel], phase) - v) * (float)++fadeAt / fadeLen;
                if (fadeAt == fadeLen) { bank = nextBank; nextBank.reset(); level = nextLevel; fadeAt = -1; }
            }
            out[i] = (float)std::clamp(v * gain, -1.0, 1.0);
            phase += freq * TABLE_N / rate;
            while (phase >= TABLE_N) phase -= TABLE_N;
        }
    }
};

// The Play tone and the keyboard's notes, mixed together.
struct Mixer {
    static constexpr int KEYS = 13, TAILS = 16;
    struct Controls {
        Synth::Bank bank;
        double toneFreq = 0, toneGain = 0;    // the Play tone
        double keyFreq[KEYS] = {}, keyGain = 0;
        unsigned held = 0;                    // keys down now, one bit each
        unsigned presses[KEYS] = {};          // counts up, so even a very quick tap is noticed
        bool struck = false;                  // false: horn, sounds while held. true: piano, fades while held
        double sustain = 3;                   // seconds for a struck note to fade to nothing (-60 dB)
    };
    struct Note { Synth s; double env = 0, freq = 0; };
    Synth tone;
    Note key[KEYS], tail[TAILS];              // tails: notes still stopping when their key plays again
    unsigned seen[KEYS] = {};
    bool wasStruck = false, primed = false;
    int rate = 48000;
    std::vector<float> part;
    double level = 1;                         // recent peak, for keeping chords from distorting

    void setRate(int r) { rate = r; reset(); }
    void reset() {
        tone = Synth(); tone.rate = rate;
        for (Note& n : key) { n = Note(); n.s.rate = rate; }
        for (Note& n : tail) { n = Note(); n.s.rate = rate; }
    }
    bool sounding() const {
        if (tone.gain >= 1e-5) return true;
        for (auto& n : key) if (n.s.gain >= 1e-5) return true;
        for (auto& n : tail) if (n.s.gain >= 1e-5) return true;
        return false;
    }

    void render(float* out, int frames, const Controls& c) {
        std::fill(out, out + frames, 0.f);
        part.resize(std::max((int)part.size(), frames));
        const double fade = std::pow(10.0, -3.0 * frames / (rate * c.sustain));
        auto add = [&](Synth& v, double freq, double gain) {
            if (gain <= 0 && v.gain < 1e-5) {      // finished: start afresh next time
                if (v.bank) { v = Synth(); v.rate = rate; }
                return;
            }
            v.render(part.data(), frames, c.bank, freq, gain);
            for (int i = 0; i < frames; i++) out[i] += part[i];
        };
        auto ring = [&](Note& n) {
            const double g = c.struck && n.env > 1e-3 ? c.keyGain * n.env : 0;
            add(n.s, n.freq, g);
            n.env = g > 0 ? n.env * fade : 0;
        };
        add(tone, c.toneFreq, c.toneGain);
        for (int k = 0; k < KEYS; k++) {
            Note& n = key[k];
            const bool down = c.held >> k & 1, hit = primed && c.presses[k] != seen[k];
            seen[k] = c.presses[k];
            n.s.attack = c.struck ? 4 : 1;
            if (!c.struck) {
                if (down) n.freq = c.keyFreq[k];
                n.env = 0;
                add(n.s, n.freq, down ? c.keyGain : 0);
                continue;
            }
            if (hit || (down && !wasStruck)) {
                if (n.s.gain >= 1e-4 && n.freq != c.keyFreq[k]) {   // same key, new octave: let the old note finish stopping
                    Note* q = &tail[0];
                    for (Note& t : tail) if (t.s.gain < q->s.gain) q = &t;
                    *q = n;
                    q->env = 0;
                    n = Note(); n.s.rate = rate; n.s.attack = 4;
                }
                n.freq = c.keyFreq[k];
                n.env = 1;
            }
            if (!down && !hit) n.env = 0;          // let go: stop (a very quick tap still sounds)
            ring(n);
        }
        for (Note& n : tail) ring(n);
        wasStruck = c.struck;
        primed = true;
        // Turn loud chords down just enough to fit; a single note never reaches this.
        const double ease = 4.0 / rate;
        for (int i = 0; i < frames; i++) {
            level = std::max({1.0, (double)std::fabs(out[i]), level + (1 - level) * ease});
            out[i] = (float)(out[i] / level);
        }
    }
};
