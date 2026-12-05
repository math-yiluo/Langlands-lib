# Fourier coefficients of lattice-periodic functions

Module `Langlands.Analysis.PeriodicFourier`, namespace `Langlands.Analysis.PeriodicFourier`.

`E` is a real normed space, `J` a finite type and `b : Basis J ℝ E` a basis. The lattice
spanned by `b` is `Λ = {∑ⱼ mⱼ bⱼ : m ∈ ℤ^J}`. A `Λ`-periodic function on `E` is the same as
a function on the torus `E / Λ`, and the angle coordinates
`x ↦ ∑ⱼ (xⱼ / 2π) bⱼ` identify `ℝ^J / (2πℤ)^J` with `E / Λ`. This module transfers the
Fourier analysis of functions on the torus `J → Circle` in
`Langlands.HarmonicAnalysis.TorusFourierDecay`, `TorusFourierInversion` and
`TorusFourierSynthesis` (coefficients `torusFourierCoeff μ f n = ∫ f · χₙ dμ`, the
derivative rule, uniqueness, decay and synthesis) to `Λ`-periodic functions on `E`.
Nothing here is new mathematics; it is the classical Fourier series of a periodic function
on `ℝ^N`, written in the coordinates of an arbitrary lattice basis.

## Definitions

- `latticePoint b m = ∑ⱼ mⱼ bⱼ` for `m : J → ℤ`.
- `IsPeriodic b g`: `g (z + latticePoint b m) = g z` for all `m` and `z`.
- `angleMap b : (J → ℝ) →L[ℝ] E`, `x ↦ (2π)⁻¹ ∑ⱼ xⱼ bⱼ`, and its inverse
  `angleCoords b z = (2π · (b.repr z j))ⱼ` (with `angleCoordsCLM` the same map as a
  continuous linear map when `E` is finite-dimensional).
- `torusLift b g : (J → Circle) → ℂ`, `w ↦ g (angleMap b (arg ∘ w))`: the torus function
  induced by `g`.
- `coeff μ b g n = torusFourierCoeff μ (torusLift b g) n`, for a measure `μ` on
  `J → Circle`: the `n`-th Fourier coefficient of `g`.
- `freq b n : E →ₗ[ℝ] ℝ`, `c ↦ ∑ⱼ nⱼ · (b.repr c j)`: the frequency of the character
  attached to `n`.
- `synth b c z = torusSynthesis Measure.count id c (finiteTorusExp (angleCoords b z))`,
  that is `∑ₘ c(m) χₘ(e^{i angleCoords b z})`: Fourier synthesis from coefficients
  `c : (J → ℤ) → ℂ`.
- `RapidDecay c`: `∑ₙ ‖n‖^k ‖c(n)‖ < ∞` for every `k : ℕ`.

## Results

Periodic functions and the torus:

- `angleMap_apply`, `angleMap_add_lattice` (adding `2π m` to the angle coordinates adds
  `latticePoint b m`), `angleMap_angleCoords`, `angleCoords_angleMap`.
- `torusLift_finiteTorusExp`: for periodic `g`, `torusLift b g (finiteTorusExp x) =
  g (angleMap b x)` (the arguments of `e^{i xⱼ}` differ from `xⱼ` by multiples of `2π`);
  `torusLift_comp_finiteTorusExp` is the same as an equality of functions.
- `continuous_torusLift`, `isSmooth_torusLift`: continuity and smoothness
  (`IsSmoothFiniteTorusFunction`) pass from a periodic `g` to `torusLift b g`, through the
  quotient map `finiteTorusExp`.
- `isPeriodic_fderiv`, `isPeriodic_fderiv_apply` (derivatives of periodic functions with
  values in any real normed space), `IsPeriodic.add`, `IsPeriodic.sub`, `IsPeriodic.comp`,
  `isPeriodic_const`: closure properties of periodicity.
- `torusPartialDeriv_torusLift`: for smooth periodic `g`, the `j`-th partial derivative of
  `torusLift b g` is the torus lift of `z ↦ (2π)⁻¹ Dg(z)(bⱼ)`.

Coefficients (`μ` a finite measure where integrals are added, left-invariant where
characters are integrated):

- `freq_apply`, `freq_basis` (`freq b n (b j) = n j`).
- Linearity: `coeff_const_mul`, `coeff_finset_sum`, `coeff_add`, `coeff_sub` (for
  continuous periodic functions); `coeff_const`: the coefficient of a constant `a` is
  `μ(T) a` at `n = 0` and `0` otherwise.
- `eq_zero_of_coeff_eq_zero` (uniqueness): for `μ` positive on open sets, a continuous
  periodic function all of whose coefficients vanish is zero. This is
  `eq_zero_of_torusFourierCoeff_eq_zero` applied to `torusLift b g`.
- `coeff_fderiv` (derivative rule): for smooth periodic `g` and `c : E`,
  `coeff μ b (z ↦ Dg(z) c) n = -(2π i · freq b n c) · coeff μ b g n`. The case `c = bⱼ`
  is `torusFourierCoeff_torusPartialDeriv` with `torusPartialDeriv_torusLift`; the general
  case follows by expanding `c = ∑ⱼ (b.repr c j) bⱼ`.
- `summable_pow_mul_norm_coeff`: for smooth periodic `g`, `∑ₙ ‖n‖^k ‖coeff μ b g n‖ < ∞`
  for every `k`. The proof bounds `‖n‖^k ≤ 2^k (1 + ∑ⱼ |nⱼ|^k)` (`one_add_norm_pow_le`)
  and uses the summability of the coefficients of the smooth functions `∂ⱼ^k (torusLift b g)`.

Synthesis:

- `RapidDecay.hasTorusMoments`: rapid decay is the moment condition of
  `TorusFourierSynthesis` for the counting measure on `J → ℤ`.
- `contDiff_synth`: for `E` finite-dimensional and `c` of rapid decay, `synth b c` is
  `C^∞` (from `contDiff_torusSynthesis_comp`).
- `finiteTorusExp_angleCoords_add_lattice`, `isPeriodic_synth`: `synth b c` is periodic.
- `torusLift_synth`: the torus lift of `synth b c` is the torus synthesis of `c`.
- `torusSynthesis_count_eq_tsum`: for `c` of rapid decay, the torus synthesis of `c` for
  the counting measure is `w ↦ ∑' m, c(-m) · conj (χₘ w)`.
- `coeff_synth`: for a finite left-invariant `μ` and `c` of rapid decay,
  `coeff μ b (synth b c) n = μ(T) · c(-n)`, where `μ(T) = μ.real univ`
  (from `torusFourierCoeff_tsum`).
