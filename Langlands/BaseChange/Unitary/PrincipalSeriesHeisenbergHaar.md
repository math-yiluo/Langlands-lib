# Haar measure on a Heisenberg group with coordinates in `E × L`

This module, in the namespace `Langlands.BaseChange.Unitary.HeisenbergShell`, treats a
topological group `H` with coordinates in `E × L`, for nonarchimedean local fields `E` and `L`,
in which the group law is a Heisenberg law. It shows that such a group is a union of compact
open subgroups (hence unimodular), and identifies its normalized Haar measure with the product
of the additive Haar measures of `E` and `L`.

The motivating example is the root group `U_α U_{2α}` of a multipliable root `α` in the
quasi-split unitary group in three variables attached to an unramified quadratic extension
`E/L`. In the coordinates `(x, t) ∈ E × L` its group law is
`(x, t)(x', t') = (x + x', t + t' + τ(x, x'))`, with `τ` given by the hermitian form. This is
the root group of Casselman, *The unramified principal series of p-adic groups I. The spherical
function*, Compositio Math. 40 (1980), §3, for a root whose half is a root. The module itself
uses only the abstract properties below.

The module makes `HarmonicAnalysis.GeneralLocalField.secondCountableTopology` (module
`Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof`) a local instance. With it the Borel
σ-algebra of `E × L` is the product σ-algebra, so continuous maps out of `E × L` are measurable.

## Heisenberg charts

`IsChart P τ`, for a homeomorphism `P : E × L ≃ₜ H` and `τ : E → E → L`, is the conjunction of

* `mul_apply`: `P(a, t) P(a', t') = P(a + a', t + t' + τ(a, a'))`;
* `ord_le`: `ord_E a + ord_E a' ≤ ord_L τ(a, a')`, with `ord = FML.ord` the normalized
  valuation (`ord 0 = ⊤`).

Elementary consequences: `tau_zero_left` (`τ(0, a) = 0`, from `ord_le`), `apply_zero`
(`P(0, 0) = 1`), `symm_one`, `inv_apply` (`P(a, t)⁻¹ = P(-a, -t - τ(a, -a))`), and the formulas
`symm_mul`, `symm_inv` for `P⁻¹` of products and inverses. `continuous_tau`: `τ(a₀, ·)` is
continuous when multiplication on `H` is, because
`τ(a₀, a) = (P⁻¹(P(a₀, 0) P(a, 0)))₂`.

## Compact open subgroups

The levels `S_k = {(x, t) : ord x ≥ -⌊k/2⌋, ord t ≥ -k}` are those of the module
`PrincipalSeriesHeisenbergShell` (`level E L k`).

* `isCompact_level`, `isOpen_level`, `zero_mem_level`: `S_k` is compact and open and contains
  `(0, 0)`. Compactness: `S_k` is a product of images of the valuation rings under
  multiplication by powers of uniformizers.
* `mul_mem_level`, `neg_mem_level`: `S_k` is stable under the Heisenberg law and inverse,
  because `ord τ(a, a') ≥ ord a + ord a' ≥ -2⌊k/2⌋ ≥ -k` and `ord` is ultrametric.
* `levelSubgroup hP k` is the subgroup `P(S_k)` of `H` (carrier `{x | P⁻¹ x ∈ S_k}`), with
  `mem_levelSubgroup`, `apply_mem_levelSubgroup`, `isCompact_levelSubgroup`,
  `isOpen_levelSubgroup`, `levelSubgroup_mono` and `exists_mem_levelSubgroup` (every element
  lies in some `P(S_k)`).
* `exists_levelSubgroup_of_isCompact`: every compact subset of `H` lies in one `P(S_k)`
  (a directed open cover of a compact set, `IsCompact.elim_directed_cover`).
* `isLimitOfCompactSubgroups`: for a subgroup `U` of a topological group `G` with a chart
  `P : E × L ≃ₜ U`, `U` satisfies `Jacquet.Localization.IsLimitOfCompactSubgroups`.
* `isUnimodularModulus`: if moreover `G` is a locally compact nonarchimedean group and `U` is
  closed, then `U` is unimodular (`Aubert.General.IsUnimodularModulus`), by
  `Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups`.

## Haar measure

Let `μ_E`, `μ_L` be additive Haar measures (Borel structures on `E`, `L`, `H`).

* `measurePreserving_mul_left`: the map `(a, t) ↦ (a₀ + a, t₀ + t + τ(a₀, a))`, which is left
  multiplication by `P(a₀, t₀)` in coordinates, preserves `μ_E × μ_L`. It is a skew product of
  translations (`MeasurePreserving.skew_product`).
* `isMulLeftInvariant_map`, `isHaarMeasure_map`: the image `P_*(μ_E × μ_L)` is a left Haar
  measure on `H`.
* `levelHaarOn_eq_map`: let `G` be a locally compact topological group, `K` a compact open
  subgroup (`Shimura.CompactOpenLevel G`), `U` a closed subgroup with a chart `P` such that
  `P(p) ∈ K` exactly when `p ∈ S_0 = O_E × O_L`. If `μ_E` and `μ_L` give the valuation rings
  volume one, then `PrincipalSeries.levelHaarOn K U hU = P_*(μ_E × μ_L)`. Proof: `U` is second
  countable (homeomorphic to `E × L`), so the two Haar measures are proportional
  (`Measure.isMulLeftInvariant_eq_smul`). Both give `U ∩ K` volume one: `levelHaarOn_level`,
  and `(μ_E × μ_L)(S_0) = 1` by `measure_level`.
* `integral_levelHaarOn`, `integrable_levelHaarOn_iff`: consequently integrals and
  integrability for `levelHaarOn K U hU` are computed in coordinates, against `μ_E × μ_L`.
