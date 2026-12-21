# Quotient measures on `H \ G` and the line `Mes G ⊗ Mes(H)^*`

This module shows how compatible quotient measures on the left coset space `H \ G` change
with the Haar measures on `G` and on the closed subgroup `H`, and it uses this to make
integration over `H \ G` a functional on the one-dimensional line `Mes G ⊗ Mes(H)^*` that
needs no choice of Haar measures.

The rescaling and change-of-measure results are in `Langlands.QuotientIntegration`, next to
the Library's notion of compatibility; the line and the functionals are in
`Langlands.HarmonicAnalysis.HaarLine`. The lines `Mes G`, `Dual H = Mes(H)^*`, the vectors
`vec`, `dualVec`, the coordinates `coord`, `dualCoord`, and the transition factor
`c(μ', μ) = haarScalarFactor μ' μ` are those of `Langlands.HarmonicAnalysis.HaarLine.Basic`.

## Source

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016).
I.2.4 (p. 35) introduces `Mes(G(F))`, the complex line carried by a Haar measure. In V.1.3
(pp. 474–475) weighted orbital integrals are defined on
`D_orb(M̃(R)) ⊗ Mes(M(R))^*` against tests in `C_c^∞(G̃(R)) ⊗ Mes(G(R))`: an orbital integral
over `G_γ \ G` uses a measure on `G` and the inverse of a measure on the centralizer `G_γ`.
This module proves this bookkeeping for quotient integration by a closed subgroup of a
locally compact group: the compatible quotient measures are `Mes G ⊗ Mes(H)^*`.

## Setting and modular hypotheses

`G` is a topological group, locally compact and second countable, with its Borel σ-algebra;
`H` is a subgroup, locally compact in the subspace topology, and `H \ G` carries a Borel
σ-algebra. Haar measures are left Haar measures.

`Langlands.QuotientIntegration.IsCompatible H μG μH ν` (in
`Langlands.Analysis.Local.QuotientMeasure`) says that `ν` is a nonzero regular measure on
`H \ G`, invariant under right translation by `G`, that the fiber average
`quotientAverage H μH f (H g) = ∫_H f(h g) dμH(h)` is `ν`-integrable for continuous compactly
supported `f`, and that the Weil formula `∫_{H\G} quotientAverage H μH f dν = ∫_G f dμG`
holds. The Library defines the fiber average, and with it compatibility, for right
invariant `μH` (right invariance makes `g ↦ ∫_H f(h g) dμH(h)` constant on cosets `H g`), so
every statement below assumes right invariance of the Haar measures on `H` that it uses, as
an explicit instance hypothesis `[μH.IsMulRightInvariant]`. The existence of a compatible
measure is the Library's `compatibleMeasureExists` (in
`Langlands.Analysis.Local.QuotientMeasureExistence`), which assumes `G` Hausdorff, `H`
closed, and right invariant Haar measures on both `G` and `H`; the canonical functional
`quotIntegral` assumes exactly this, as instance hypotheses on the reference Haar measures
`haar` of `G` and of `H`. Second countability of `G` gives second countability of `H`, used
through Mathlib's `isMulLeftInvariant_eq_smul` to write any Haar measure as `c(μ', μ) • μ`.

## Results

In `Langlands.QuotientIntegration`:

- `quotientAverage_smul_apply`: the fiber average for `b • μH` is `b` times the fiber
  average for `μH`.
- `IsCompatible.smul_smul`: if `ν` is compatible with `(μG, μH)` and `a, b ≠ 0`, then
  `(a / b) • ν` is compatible with `(a • μG, b • μH)`. `IsCompatible.congr_measures`
  transports compatibility along equalities of measures.
- **`IsCompatible.haar_change`**: for a closed subgroup `H`, Haar measures `μG, μG'` on `G`
  and right invariant Haar measures `μH, μH'` on `H`, if `ν` is compatible with `(μG, μH)`
  and `ν'` with `(μG', μH')`, then `ν' = (c(μG', μG) / c(μH', μH)) • ν`.
- **`IsCompatible.integral_haar_change`**: in the same situation,
  `∫ φ dν' = (c(μG', μG) / c(μH', μH)) ∫ φ dν` for every `φ : H \ G → ℂ`.
- `IsCompatible.of_haar_change`: if `ν` is compatible with `(μG, μH)`, then
  `(c(μG', μG) / c(μH', μH)) • ν` is compatible with `(μG', μH')`.
- `isMulRightInvariant_of_haar`: in a second countable locally compact group, if one Haar
  measure is right invariant, every Haar measure is.
- `exists_isCompatible`: if `G` is Hausdorff, `H` is closed and some Haar measures on `G`
  and on `H` are right invariant, every pair of Haar measures `(μG, μH)` has a compatible
  quotient measure.

In `Langlands.HarmonicAnalysis.HaarLine`:

- **`QuotLine G H := Mes G ⊗ Dual H`**, the line of quotient measures, with the vector
  `quotVec G H μG μH = vec μG ⊗ dualVec μH` and the coordinate isomorphism
  `quotCoord G H μG μH : QuotLine G H ≃ₗ[ℂ] ℂ` (`quotCoord_tmul`, `quotCoord_quotVec_self`,
  `quotCoord_symm_apply`). `finrank_quotLine`: the line is one-dimensional.
- Transition laws: `quotVec_eq_smul`,
  `quotVec μG' μH' = (c(μG', μG) / c(μH', μH)) • quotVec μG μH`, and `quotCoord_eq_mul`,
  `quotCoord μG μH x = (c(μG', μG) / c(μH', μH)) · quotCoord μG' μH' x`. These hold without
  second countability or right invariance.
- `quotIntegralOf μG μH ν φ : Module.Dual ℂ (QuotLine G H)` is
  `x ↦ (∫ φ dν) · quotCoord μG μH x`; its value at `quotVec μG μH` is `∫ φ dν`
  (`quotIntegralOf_apply`, `quotIntegralOf_quotVec`).
- **`quotIntegralOf_eq`** (independence): for two compatible triples `(μG, μH, ν)` and
  `(μG', μH', ν')` the two functionals are equal, for every `φ`.
  `quotIntegralOf_quotVec_of_isCompatible`: the functional of one compatible triple takes the
  value `∫ φ dν'` at the quotient vector of another compatible triple `(μG', μH', ν')`.
- **`quotIntegral hH φ`**, the canonical quotient integral, for `G` Hausdorff, `H` closed and
  right invariant reference Haar measures: the functional `quotIntegralOf` of the reference
  Haar measures and a compatible measure for them. `quotIntegral_quotVec`: for every
  compatible triple `(μG, μH, ν)`, `quotIntegral hH φ (quotVec μG μH) = ∫ φ dν`;
  `quotIntegral_eq`: `quotIntegral hH φ = quotIntegralOf μG μH ν φ`.
- `quotIntegral_quotientAverage` (the Weil formula in the line): for Haar measures `μG`,
  `μH` and continuous compactly supported `f` on `G`,
  `quotIntegral hH (quotientAverage H μH f) (quotVec μG μH) = ∫ f dμG`.

## Proofs

`IsCompatible.smul_smul` checks the five fields of `IsCompatible` directly, using
`quotientAverage_smul_apply` and Mathlib's `integral_smul_nnreal_measure`.
`IsCompatible.haar_change` rescales `ν` by `c(μG', μG) / c(μH', μH)`, which by
`IsCompatible.smul_smul` and `isMulLeftInvariant_eq_smul` gives a measure compatible with
`(μG', μH')`, and concludes with the uniqueness of compatible measures,
`IsCompatible.unique` (in `Langlands.Analysis.Local.QuotientCompatibleScaling`).
`exists_isCompatible` applies `compatibleMeasureExists` to the reference Haar measures, whose
right invariance follows from `isMulRightInvariant_of_haar`, and transports the measure with
`IsCompatible.of_haar_change`. `quotIntegralOf_eq` combines `IsCompatible.haar_change` with
`quotCoord_eq_mul`: the factor `c(μG', μG) / c(μH', μH)` of the measure cancels against
that of the coordinate. The statements on `quotIntegral` follow from `quotIntegralOf_eq` and
the Weil formula field `IsCompatible.integral_formula`.
