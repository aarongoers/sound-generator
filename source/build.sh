#!/bin/sh
# Needs mingw-w64
set -e
x86_64-w64-mingw32-windres app.rc -O coff -o app.res
x86_64-w64-mingw32-g++ -std=c++17 -O2 -Wall -municode -mwindows -static -s main.cpp app.res -o WaveSketch.exe -lgdiplus -lole32 -luuid -lavrt -lcomdlg32 -lshell32 -ladvapi32 -ldwmapi -lgdi32
