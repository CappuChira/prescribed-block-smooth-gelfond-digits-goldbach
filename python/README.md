# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Gelfond / Thue–Morse and Missing-Digit Goldbach*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothGelfondDigitsGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_gelfond_digits_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothGelfondDigitsGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Riesz-Product Spike $|S_{\mathrm{TM}}(2^k; 1/3)| = 3^{k/2}$, VK Smooth Dampening & Newman Bias (R1)**: Verifies $|S_{\mathrm{TM}}(2^k; 1/3)| = 3^{k/2}$ for $k \in \{2, 4, 6, 8, 10, 12\}$ (`729 = 4096^{0.79248}`), confirms smooth multiplier dampening $\mu_{\mathrm{unw}}(3; \alpha_1)$ from `0.36603` at $K = 2$ to `0.00552` at $\alpha_1 = 0.99$, and verifies Newman's finite `-3.17%` prime bias (`4492 / 9592 = 0.46831`) versus `+6.86%` excess on multiples of $3$ and `+1.04%` excess on $1000$-smooth integers up to $10^5$.
2. **Base-$q$ Mod-$(q-1)$ Congruence Collapse vs. Coprime Gelfond Equidistribution (R2)**: Certifies $s_q(n) \equiv n \pmod{q - 1}$ for all $n \in [1, 10000]$ across $q \in \{2, 3, 4, 8, 10, 16\}$, verifies `100%` congruence locking for base-10 $m \in \{3, 9\}$ (`0` primes in $a \equiv 0, 6 \pmod 9$, only $p = 3$ in $a \equiv 3 \pmod 9$), and checks genuine multi-class population for coprime moduli $m \in \{2, 5, 7\}$.
3. **Exact `6:8:9` 3-Tier Maynard Missing-Digit Asymmetry & Dual-Channel Carry Wave (R3)**: Verifies all 10 base-10 omitted-digit prime ratios up to $10^5$ (`0.49335` coprime vs. `0.65988` non-zero non-coprime [`1.3375x` vs. exact `4/3`] vs. `0.74249` zero [`1.5050x` vs. exact `3/2`]), checks exact closed-form coprime-to-10 counts ($3\cdot 9^{k-1}$, $4\cdot 9^{k-1}$, $(9^k-1)/2$), quantifies $\delta_{\mathrm{dig}} = 1 - \frac{\log 9}{\log 10} \approx 0.04576$ and shifted short-interval exponents, and verifies the `2.001x` dual-channel miss-`'7'` mod-10 carry wave vs. flatter single-channel sums.
4. **Digital-Multiplicative Siegel Decoupling & Zero-Saddle-Shift VK Closure (R4)**: Verifies unshifted VK Parseval margins (`75.70x` at $\log X = 10^{12}$, `652.08x` at $\log X = 10^{18}$), unweighted smooth unit-mean singular factors and Siegel clearance at $p_{\mathrm{clear}} = 3$, and `90` brute-force binary + ternary character-sum cases across $\alpha \in \{0.85, 0.95, 0.99\}$ and $p \in \{3, 5, 7, 11, 13\}$ (including $p \mid N$) with `max_ratio = 1.000000`.
5. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits 16 numerical constants, exponents, and inequalities in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
6. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`68`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints in `paper/refs.bib`), and `0` raw PII hits across all 9 package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothGelfondDigitsGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
