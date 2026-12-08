# A regularized Fourier transform of a homogeneous kernel on `ℂ`

Module `Langlands.Covering.KazhdanPatterson.KPComplexRegularizedTate`, namespace
`Langlands.KazhdanPatterson.ComplexRegularizedTate`.

This module computes the Fourier transform of the homogeneous function

`K(v) = (v/|v|)^d |v|^(2σ-2)`  (`kernel d σ`, with value `0` at `v = 0`)

on `ℂ` in the strip `0 < Re σ < 1/2`, where the transform does not converge absolutely, and it
proves the one-variable identity that this transform gives for the integral of a character
against a convolution with `K`. The module `KPComplexSimpleContinuation` uses this one-variable
identity to continue the Jacquet integral across the wall of a simple reflection. On that
continuation the module `KPComplexSimpleJacquetFunctionalEquation` builds its proof of the
functional equation of Kazhdan–Patterson, *Metaplectic forms*, Theorem I.6.6, for a simple
reflection. There `K` is the kernel
`ω_α(v) |v|_ℂ⁻¹` of the intertwining integral of the simple root `α` on the chart, up to sign
(`KPComplexSimpleFiber`), with `d = kᵢ - kⱼ` and `σ = sᵢ - sⱼ`.

## Conventions

All integrals are taken for `Langlands.LocalFactor.ComplexTate.measure`, twice Lebesgue measure
on `ℂ`, and the character is `traceChar z = exp(4πi Re z)`, as in the complex Tate theory of the
Library (`Langlands.LocalFactor.Archimedean.ComplexTateIdentity`). The Library's
`fourier f y = ∫ traceChar (x y) f(x) dx` is the Fourier transform of a Schwartz function, and
`transform φ z = ∫ traceChar (z v) φ(v) dv` is the same transform for an integrable `φ`. The
constant is

`gammaFactor d σ = i^|d| Γ_ℂ(σ + |d|/2) / Γ_ℂ(1 - σ + |d|/2)`.

## The kernel

* `kernel_eq_of_ne`: for `v ≠ 0`, `K(v) = v^d (|v|²)^(σ - 1 - d/2)`.
* `hasDerivAt_kernel`: for `v ≠ 0`, `K` has derivative `kernelDeriv d σ v =
  K(v) (d/v + (2σ - 2 - d) Re v / |v|²)` in the real direction `1`;
  `norm_kernelDeriv_le` bounds it by `(|d| + |2σ - 2 - d|) |v|^(2 Re σ - 3)`.
* `continuousAt_kernel`, `measurable_kernel`, `norm_kernel`.

## The Tate identity in the form used

`zeta_fourier_eq`: for a Schwartz function `f` and `0 < Re σ < 1`,

`∫ (fourier f)(v) K(v) dv = gammaFactor d σ · ∫ f(v) K̃(v) dv`, with `K̃ = kernel (-d) (1 - σ)`.

This is J. Tate's local functional equation (*Number theoretic background*, 1979, (3.2.1) and
(3.2.5)) with, on the untransformed side, the character `c(z) = (z/|z|)^{-d} |z|_ℂ^{1-σ}` of
weight `-d` and exponent `1 - σ`, so that `K̃(v) = c(v) |v|_ℂ⁻¹` (`|v|_ℂ = |v|²`). Its
complementary character `ĉ = c⁻¹ |·|_ℂ = (z/|z|)^d |z|_ℂ^σ` gives `K(v) = ĉ(v) |v|_ℂ⁻¹` on the
Fourier side. The identity is obtained from the Library's `tate_identity` against the Gaussian
`gaussSchwartz (-d)` (the same computation as in
`Langlands.LocalFactor.Archimedean.ComplexTateProof`), with `m = -d`, `u = 1 - σ`.

## The regularized transform (`transform_near_sub_transform_farDeriv`)

A smooth bump `cutoff` (from `cutoffBump : ContDiffBump (0 : ℂ)`, equal to `1` on the closed
unit disc and `0` outside the disc of radius `2`) splits `K = near + far` with
`near = cutoff · K`, integrable for `Re σ > 0` (`integrable_near`), and `far = (1 - cutoff) K`,
bounded by `1` for `Re σ ≤ 1` (`norm_far_le`). The derivative of `far` in the direction `1`,

`farDeriv = -(∂ cutoff) K + (1 - cutoff) kernelDeriv`  (`hasLineDerivAt_far`),

is integrable for `0 < Re σ < 1/2` (`integrable_farDeriv`): near the origin it is the product
of `K` with a compactly supported smooth function, and at infinity it is
`O(|v|^(2 Re σ - 3))` with `3 - 2 Re σ > 2`.

**Theorem** (`transform_near_sub_transform_farDeriv`). For `0 < Re σ < 1/2`,

`transform near 1 - transform farDeriv 1 / (4πi) = gammaFactor d σ`.

Formally the left side is `∫ K(v) e(v) dv`: integrating `far · e` by parts in the direction `1`,
where `∂ e(v) = 4πi e(v)`, turns `∫ far(v) e(v) dv` into `-(4πi)⁻¹ ∫ farDeriv(v) e(v) dv`.

*Proof.* `defect_eq_zero` shows, for every `z ≠ 0`,
`4πi Re z · (transform near z - gammaFactor d σ · K̃(z)) = transform farDeriv z`. For a real
smooth compactly supported `g`, put `g₀ = g` and `f₀(x) = 4πi Re x · g(x)` as Schwartz functions.
Differentiation under the integral sign gives `∂ (fourier g₀) = fourier f₀`
(`hasLineDerivAt_fourier`). In `zeta_fourier_eq` for `f₀`, the `near` part is
`∫ f₀(x) transform near x dx` by Fubini (`integral_fourier_mul`); the `far` part is
`-∫ (fourier g₀) farDeriv` by integration by parts (`integral_fourier_mul_far`, using Mathlib's
`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`), and then
`-∫ g₀(x) transform farDeriv x dx` by Fubini. Hence `∫ g(x) · defect(x) dx = 0` for all such `g`
(`integral_smul_defect`). The function `defect` is continuous on `ℂ ∖ {0}`, so it vanishes
there by the fundamental lemma of the calculus of variations
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) and
`MeasureTheory.Measure.eqOn_open_of_ae_eq`. At `z = 1`, `K̃(1) = 1`.

## The fiber identity

Let `φ, φ' : ℂ → ℂ` be continuous, with `φ' y` the derivative of `φ` at `y` in the real direction
`1`, and `|φ(y)|, |φ'(y)| ≤ C (1 + |y|)^(-p)` for some `p > 2`. Let
`H(y) = ∫ K(v) φ(y + v) dv`.

* `hasLineDerivAt_kernel_conv` (`0 < Re σ ≤ 1`): `H` has derivative
  `H'(y) = ∫ K(v) φ'(y + v) dv` in the direction `1` (differentiation under the integral sign,
  dominated by `C 2^p |K(v)| (1 + |y + v|)^(-p)`).
* `integral_traceChar_neg_mul_kernel_conv_deriv` (`0 < Re σ < 1/2`): `H'` is integrable and

  `∫ e(-y) H'(y) dy = 4πi · gammaFactor d σ · ∫ e(-y) φ(y) dy`.

*Proof.* Integration by parts in `v` (`integral_far_mul_comp_add`) gives
`H'(y) = ∫ near(v) φ'(y + v) dv - ∫ farDeriv(v) φ(y + v) dv`; both terms are integrable in `y`
(`integrable_prod_mul_comp_add` and Fubini). For integrable `L`, Fubini and the translation
`y ↦ y - v` give `∫ e(-y) ∫ L(v) ψ(y + v) dv dy = transform L 1 · ∫ e(-w) ψ(w) dw`
(`integral_traceChar_neg_mul_conv`), and integration by parts against the character gives
`∫ e(-y) φ'(y) dy = 4πi ∫ e(-y) φ(y) dy` (`integral_traceChar_neg_mul_deriv`). The theorem
`transform_near_sub_transform_farDeriv` then gives the constant.
