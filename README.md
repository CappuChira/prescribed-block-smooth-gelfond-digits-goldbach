# Prescribed-Block Short-Interval Smooth Gelfond / Thue–Morse and Missing-Digit Goldbach

Self-contained ArXiv manuscript, 100% pure-standard-library Python verification suite, and standalone zero-axiom Lean 4.36.0 kernel certificate establishing unconditional **prescribed-block short-interval asymptotics** for smooth binary Goldbach representations
$$N = p + s \qquad \bigl(p \le H = X^\eta,\; p \in \mathcal{P}_{\mathrm{dig}},\; s \in \mathcal{S}(X, y)\bigr)$$
over connected macroscopic blocks $N \in [X, X + X^\theta]$, together with **pointwise short-interval ternary asymptotics** $N = p_1 + p_2 + s$ ($p_1, p_2 \le N^\eta$, $p_1, p_2 \in \mathcal{P}_{\mathrm{dig}}$) valid for *every* sufficiently large integer $N$ (zero exceptional set), uniformly across the Vinogradov–Korobov smoothness range $\exp(C_0(\log X)^{2/3}(\log\log X)^{4/3}) \le y \le 2X$. Here $\mathcal{P}_{\mathrm{dig}}$ denotes either a Gelfond sum-of-digits class $s_q(p) \equiv a \pmod m$ (in particular the Thue–Morse prime parity classes $s_2(p) \equiv 0, 1 \pmod 2$) or a Maynard base-10 omitted-digit prime set ($d \notin \mathrm{digits}_{10}(p)$).

**Zero unrefereed dependencies**: every analytic input in `paper/refs.bib` is strictly peer-reviewed (100% live Crossref `200 OK` journal/book DOIs, zero preprints in `paper/refs.bib`).

## Main Theorems

1. **Riesz-Product Spike $H^{\log 3 / (2\log 2)} \approx H^{0.79248}$ at $\alpha = 1/3$, VK Smooth Dampening & Newman Bias (Theorem 1.1 & Section 2)**:
   - Proves the exact Riesz-product evaluation $|S_{\mathrm{TM}}(2^k; 1/3)| = 3^{k/2} = (2^k)^{\log 3 / (2\log 2)}$ (so $|S_{\mathrm{TM}}(4096; 1/3)| = 729 = 4096^{0.79248}$).
   - Quantifies how this $q = 3$ spectral spike couples with the unweighted smooth Ramanujan multiplier $\mu_{\mathrm{unw}}(3; \alpha_1) = \frac{3^{1-\alpha_1}-1}{2}$: strong coupling `0.36603` at ultra-smooth $K = 2$ ($\alpha_1 = 1/2$), crushed automatically to `0.00552 -> 0` across the Vinogradov–Korobov smoothness window ($\alpha_1 \to 1^-$).
   - Isolates Newman's finite `-3.17%` prime bias (`4492 / 9592 = 0.46831` even-bitcount primes up to $10^5$, compensating the `+6.86%` Newman excess on multiples of $3$ and `+1.04%` excess on $1000$-smooth integers) from unconditional asymptotic $50\% / 50\%$ binary and ternary Goldbach closure.

2. **Base-$q$ Mod-$(q-1)$ Congruence Collapse vs. Coprime Gelfond Equidistribution on $[1, H]$ (Theorem 1.2 & Section 3)**:
   - Rigorously separates the degenerate congruence-collapse regime $m \mid (q - 1)$ (where $s_q(n) \equiv n \pmod{q - 1}$ forces `100%` congruence locking mod `3` and mod `9` in base 10, leaving `0` primes in $a \equiv 0, 6 \pmod 9$ and only $p = 3$ in $a \equiv 3 \pmod 9$) from the genuine non-congruence coprime regime $\gcd(m, q - 1) = 1$.
   - Exploits the structural fact that the short-interval Goldbach prime $p \le H = X^\eta$ ranges over the **full** initial interval $[1, H]$ rather than $[X, X + H]$, allowing Mauduit–Rivat (2010 *Annals*), Martin–Mauduit–Rivat (2014 *Acta Arith.*), and Spiegelhofer (2020 *Compositio*) to deliver unconditional power-saving prime equidistribution in residue classes on $[1, H]$ with zero short-interval digital obstruction.

3. **Exact `6 : 8 : 9` 3-Tier Maynard Missing-Digit Asymmetry, Exponent Shift & Dual-Channel Carry Wave (Theorem 1.3 & Section 4)**:
   - Proves and empirically certifies the exact base-10 omitted-digit prime-density hierarchy across all 10 digits on $[1, 10^k)$:
     - **Tier 6 — coprime $\{1, 3, 7, 9\}$**: density $\frac{3}{4}(9/10)^{k-1}$ (Maynard constant $\frac{5}{6}$; empirical average `0.49335` at $10^5$ vs. exact `0.49208`),
     - **Tier 8 — non-zero non-coprime $\{2, 4, 5, 6, 8\}$**: density $(9/10)^{k-1}$ (Maynard constant $\frac{10}{9}$, exact **`4/3x`** boost; empirical average `0.65988`, ratio `1.3375x`),
     - **Tier 9 — zero $\{0\}$**: density $\frac{9}{8}(9/10)^{k-1} - \frac{1}{8 \cdot 10^{k-1}}$ (Maynard constant $\frac{5}{4}$, exact **`3/2x`** boost because `0` is also forbidden as leading digit; empirical `0.74249`, ratio `1.5050x`).
   - Quantifies the polynomial thinning loss $H^{-\delta_{\mathrm{dig}}}$ ($\delta_{\mathrm{dig}} = 1 - \frac{\log 9}{\log 10} \approx 0.04576$): leaves the smooth VK Parseval margin completely unshifted while shifting only the prime short-interval threshold by $(1 - \delta_{\mathrm{dig}})^{-1} \approx 1.04795$ (e.g., $\eta_{\min}$ shifts from $0.45$ to $0.47158 < \frac{1}{2}$ for $\theta = \frac{3}{4}, v = 10$).
   - Contrasts flat single-channel smooth sums against the **`2.001x`** dual-channel miss-`'7'` mod-10 carry wave (`75,186` at $N \equiv 0 \pmod{10}$ vs. `150,462` at $N \equiv 3 \pmod{10}$ for $p, s \le 5000$, even-only max/min jumping from `1.146x` to `1.725x`).

4. **Digital-Multiplicative Siegel Decoupling & Zero-Saddle-Shift VK Closure (Theorem 1.4, Proposition 5.1 & Section 5)**:
   - Establishes that single-channel digital prime restrictions leave the Hildebrand–Tenenbaum smooth saddle $\alpha_1(X, y)$ completely unshifted, preserving the full **`75.70x`** Vinogradov–Korobov Parseval margin at $\log X = 10^{12}$ and **`652.08x`** at $\log X = 10^{18}$.
   - Proves unconditional unweighted smooth local Siegel clearance at **$p_{\mathrm{clear}} = 3$** ($B_{\mathrm{unw}}(p; \alpha_1) = \frac{p(p^{1-\alpha_1}-1)}{(p-1)^2} \to 0 < \frac{1}{2}$ on VK), with explicit mod-3/mod-5 handling for degenerate $m \mid (q-1)$ vs. coprime $\gcd(m, q-1) = 1$, verified across `90` brute-force binary and ternary character-sum cases (including $p \mid N$) with `max_ratio = 1.000000`.

## Strict Scope Separation: Machine Checks vs. Analytic Proofs

| Layer | Exact Scope Checked / Proved | Explicitly Outside Scope |
| :--- | :--- | :--- |
| **`lean/PrescribedBlockSmoothGelfondDigitsGoldbach.lean`** | Standalone Lean 4.36.0 (`0` imports, `0` Mathlib, `0` `sorry`, `0` `omega`/`rw`/`simp`, literally `[]` zero axioms on all 8 theorems): certifies exact Eisenstein-integer squared norms $|S_{\mathrm{TM}}(2^k; 1/3)|^2 = 3^k$ for $k \in \{2, 4, 6, 8\}$ and exact rational VK dampening $\mu_{\mathrm{unw}}(3; \alpha_1)$ bounds (`0.366 > 0.36` at $K = 2$ vs. `< 0.006` at $\alpha_1 = 0.99$); exact base-$q$ congruence identity $s_q(n) \equiv n \pmod{q - 1}$ across $q \in \{3, 4, 10\}$ on $[1, 400]$ and base-10 mod-9 prime collapse vs. coprime $m = 2, 5$ population; exact closed-form `6:8:9` Maynard coprime-to-10 digit counts ($3\cdot 9^{k-1}$, $4\cdot 9^{k-1}$, $(9^k - 1)/2$) for $k \in \{2, 3, 4, 5\}$ and exact `4/3` & `3/2` ratios; exact rational $\delta_{\mathrm{dig}}$ exponent-shift bounds ($\eta_{\min}^{\mathrm{dig}} < \frac{1}{2}$ binary, $< 1$ ternary at $v = 10$); zero-saddle-shift VK Parseval margins (`> 75.69x` at $10^{12}$, `> 652.07x` at $10^{18}$); unweighted smooth unit-mean singular factors and Siegel clearance $B_{\mathrm{unw}}(3; \alpha) < \frac{1}{2}$ at $p_{\mathrm{clear}} = 3$; dual-channel vs. single-channel last-digit carry-table asymmetry; and finite Thue–Morse (both $s_2(p) \equiv 0, 1 \pmod 2$) and missing-`'7'` smooth binary (`[10, 124]`) & ternary (`[15, 121]`) Goldbach positivity. | Does **not** formalize infinite asymptotics ($X, N \to \infty$), Mauduit–Rivat carry-propagation Fourier bounds, Maynard Fourier $L^1$/sieve estimates, Spiegelhofer level-of-distribution theorems, Hildebrand–Tenenbaum saddle asymptotics, Guth–Maynard large-value bounds, or circle-method integrals. |
| **`python/verify_prescribed_block_smooth_gelfond_digits_goldbach.py`** | 100% pure-stdlib (`python -I`, zero third-party packages, zero `PIL`): verifies $|S_{\mathrm{TM}}(4096; 1/3)| = 729 = 4096^{0.79248}$, $\mu_{\mathrm{unw}}(3; \alpha_1)$ across regimes (`0.36603 -> 0.00552`), Newman's `-3.17%` prime bias vs. `+6.86%` multiple-of-3 excess, base-10 mod-9 `100%` congruence lock vs. coprime $m = 2, 5, 7$ equidistribution, all 10 base-10 Maynard omitted-digit ratios (`6:8:9`, `1.338x` vs `4/3`, `1.505x` vs `3/2`), single-channel vs. `2.001x` dual-channel miss-`'7'` carry wave, unshifted VK margins (`75.70x` at $10^{12}$, `652.08x` at $10^{18}$), `90` brute-force binary/ternary Siegel character-sum cases (`max_ratio = 1.000000`), `16` 50-digit `Decimal` manuscript audits, static LaTeX/BibTeX/live-Crossref (`68/68` DOIs)/zero-PII audits across all 9 files, and live Lean 4.36.0 execution. | Bounded finite computations do **not** prove universal analytic statements for arbitrary $X, N \to \infty$. |
| **`paper/main.tex`** | Contains all complete, unconditional human-readable analytic proofs of Theorems 1.1–1.4 and Proposition 5.1 built exclusively on the 68 strictly peer-reviewed references in `paper/refs.bib`. | External analytic theorems are cited from peer-reviewed journals/books; unrefereed preprints are excluded from `paper/refs.bib`. |

## Repository Layout

- `README.md` — Package overview, main theorems, strict scope separation, and reproduction commands
- `CITATION.cff` — Standard CFF 1.2.0 citation metadata
- `LICENSE` — MIT License
- `.gitignore` — Clean build/cache ignore rules
- `paper/main.tex` — Complete self-contained ArXiv LaTeX manuscript
- `paper/refs.bib` — 68 strictly peer-reviewed BibTeX entries (100% live Crossref `200 OK` DOIs, zero preprints)
- `lean/PrescribedBlockSmoothGelfondDigitsGoldbach.lean` — Standalone zero-Mathlib Lean 4.36.0 kernel certificate (8/8 theorems, `< 15s`, literally `[]` zero axioms)
- `python/verify_prescribed_block_smooth_gelfond_digits_goldbach.py` — 100% pure-stdlib Python verifier
- `python/README.md` — Verification suite guide

## Quick Reproduction

```bash
lean lean/PrescribedBlockSmoothGelfondDigitsGoldbach.lean
python -I python/verify_prescribed_block_smooth_gelfond_digits_goldbach.py
```
