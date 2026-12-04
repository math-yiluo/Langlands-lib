# Smoothing square-integrable classes on the norm-one quotient

Let `G¹ = HarrisUnitaryGroup n I d`, `Δ` a subgroup, `Q = Δ \ G¹`, `q : G¹ → Q` the projection
and `S∞ = harrisUnitarySmoothQuotient n I d Δ`. This module proves the Gårding smoothing
property of the right regular representation on `L²(Q)`: integrating the right translates of a
square-integrable class against a smooth compactly supported weight produces the class of a
smooth function.

## The right convolution

`harrisUnitaryRightConvolution Δ μ φ w` is the function `x ↦ ∫ φ(a) w(q(x a)) dμ(a)` on `G¹`,
for a measure `μ` on `G¹`, a weight `φ : G¹ → ℂ` and a function `w : Q → ℂ`. It is invariant
under left translation by `Δ` (`harrisUnitaryRightConvolution_mul`).
`harrisUnitaryQuotientConvolution Δ μ φ w` is its descent to `Q`, evaluated on cosets by
`harrisUnitaryQuotientConvolution_mk`.

## Results

In the following, `Δ` is discrete, `μ` is a Haar measure on `G¹` and `ν` is a measure on `Q`
compatible with `μ` and the counting measure of `Δ` (`IsCompatible`, Weil's formula).

- `harrisUnitary_quasiMeasurePreserving_mk`: `q` maps `μ` to a measure absolutely continuous
  with respect to `ν`. By Weil's formula for nonnegative functions
  (`IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`), `μ(q⁻¹ s)` is the
  `ν`-integral of a function vanishing outside `s`.
- `integrableOn_harrisUnitaryPullback`: for finite `ν` and `w ∈ L²(ν)`, the pullback `w ∘ q` is
  integrable on every compact subset of `G¹`. Integrate it against a continuous compactly
  supported weight equal to `1` on the compact set (`quotientConvolutionKernel`).
- `harrisUnitaryRightConvolution_congr`, `harrisUnitaryQuotientConvolution_congr`: the
  convolutions depend only on the class of `w` modulo `ν`-null sets. The two functions agree
  `μ`-almost everywhere after composing with `q` (first item) and with the measure-preserving
  left translation `a ↦ x a`.
- `contMDiff_harrisUnitaryRightConvolution`: for finite `ν`, smooth compactly supported `φ` and
  `w ∈ L²(ν)`, the right convolution is smooth on `G¹`. In the chart `Y ↦ x₀ exp(Y)` at `x₀`,
  left invariance of `μ` rewrites the value at `x₀ exp(Y)` as
  `∫ φ(exp(Y)⁻¹ x₀⁻¹ b) w(q b) dμ(b)`. For `‖Y‖ ≤ 1` the integrand vanishes outside the
  compact set `C = {x₀ exp(Y) a : ‖Y‖ ≤ 1, a ∈ supp φ}`. On `C` the weight `w ∘ q` is
  integrable (second item) and the kernel `(Y, b) ↦ φ(exp(Y)⁻¹ x₀⁻¹ b)` is jointly smooth.
  Differentiation under the integral sign over the compact space `C`
  (`compactManifoldIntegrableWeight`) gives smoothness near `Y = 0`.
- `harrisUnitaryQuotientConvolution_mem`: under the same hypotheses the descended convolution
  lies in `S∞` (`mem_harrisUnitarySmoothQuotient_iff`).
- `harrisUnitaryQuotientL2_integral_ae_eq`: for discrete `Δ`, compact `Q`, a square-integrable
  realization `L`, any Haar measure `μ` and integrable `φ`, the orbit integrand
  `g ↦ φ(g) • L.rightAction g w` is Bochner integrable. Its integral
  `∫ φ(g) • L.rightAction g w dμ(g)` is represented almost everywhere by
  `harrisUnitaryQuotientConvolution Δ μ φ w`. This is `integratedTranslationPointwise` for the
  right action of `G¹` on `Q`, which preserves `L.measure`
  (`harrisUnitaryQuotientL2_measurePreserving`). It does not use a compatibility hypothesis.
- `exists_harrisUnitaryQuotientL2_integral_eq` (**Gårding smoothing**): for discrete `Δ`,
  compact `Q`, a square-integrable realization `L`, any Haar measure `μ`, a smooth compactly
  supported `φ` and `u ∈ Lp ℂ 2 L.measure`, there is `h ∈ S∞` with
  `∫ φ(g) • L.rightAction g u dμ(g) = L.smoothEmbedding h`. For the Haar measure
  `μ₀ = c • haar` compatible with `L.measure` (`exists_harrisUnitaryQuotientL2_isCompatible`),
  take `h` to be the descended convolution. Any other Haar measure is a scalar multiple of
  `μ₀` (`Measure.isMulLeftInvariant_eq_smul`).

This is the smoothing step in the identification of smooth vectors of `L²(Γ \ G)` with smooth
functions, Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed. (2000), III.7.9 and VII.3.1. The Lean proof differentiates a
parameter integral over a compact set instead of using Sobolev estimates.
