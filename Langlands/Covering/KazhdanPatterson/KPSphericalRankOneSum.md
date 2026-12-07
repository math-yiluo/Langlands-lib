# The rank-one spherical integral as a sum over `F / 𝒪`

Module `Langlands.Covering.KazhdanPatterson.KPSphericalRankOneSum`, namespace
`Langlands.KazhdanPatterson`.

Let `F` be a nonarchimedean local field with valuation ring `𝒪`. The module
`KPSphericalRankOne` evaluates the rank-one integral of a spherical vector,
`integral_scalarValue_inv_mul_kpTransvectionLift`:
`∫_F S_f(g⁻¹ x̃(z)) dz = m (1 - q⁻¹ λ) / (1 - λ) S_f(1)`, where `m` is the Haar mass of
`𝒪`, `q` the residue cardinality and `λ = χ_{k k'}(π)`. The sum over `F / 𝒪` of the
values at coset representatives equals this integral divided by `m`. In that form no
measure appears.

## Definitions

- `integerAddSubgroup F`: the valuation ring `𝒪 = (ValuativeRel.valuation F).integer`
  as an additive subgroup of `F`, with `mem_integerAddSubgroup_iff`.

## Results

- `isOpen_integerAddSubgroup`, `isCompact_integerAddSubgroup`: `𝒪` is open and
  compact.
- `countable_quotient_integerAddSubgroup`: given an element `π` of order `1`, the
  quotient `F / 𝒪` is countable. The quotient is discrete because `𝒪` is open. Every
  `x ∈ F` lies in the compact set `π^{-j} 𝒪` for some natural number `j`
  (`j = max(0, -ord x)`), and the image of each of these sets in the discrete quotient
  is finite.
- `hasSum_measure_integer_mul_of_integrable`: let `μ` be an additive Haar measure on
  `F` and `φ : F → ℂ` an integrable function with `φ(z + a) = φ(z)` for all `a ∈ 𝒪`.
  Then the family `y ↦ μ(𝒪) φ(y₀)` over `y ∈ F / 𝒪`, where `y₀` is the chosen
  representative (`Quotient.out`), has sum `∫_F φ dμ`. The proof partitions `F` into the
  cosets `y₀ + 𝒪`. It sums the integrals over these countably many disjoint
  measurable sets (`hasSum_integral_iUnion`), and on each coset translation
  invariance of `μ` and of `φ` gives `μ(𝒪) φ(y₀)`.
- `integrable_of_shell`: the functions treated by `integral_eq_of_shell` are integrable.
  These are the functions equal to `S` on `𝒪`, to `0` on the elements of negative
  order not divisible by `n`, and to `q^{-n(j+1)} l^{j+1} S` on the elements of order
  `-n(j+1)`, with `‖l‖ < 1`. If such a function were not integrable, its Bochner
  integral would be `0`. By `integral_eq_of_shell` the integral is
  `m (1 - q⁻¹ l) / (1 - l) S`, where `m ≠ 0` because `𝒪` is open and compact,
  `1 - l ≠ 0` because `‖l‖ < 1`, and `1 - q⁻¹ l ≠ 0` because `q > 1`
  (`LocalField.residueCardinality_gt_one`). So `S = 0`, and the function then vanishes
  everywhere, which is integrable.
- `KPPrincipalSeriesCharacter.hasSum_scalarValue_inv_mul_kpTransvectionLift`: under the
  hypotheses of `integral_scalarValue_inv_mul_kpTransvectionLift` (a canonical tame
  datum, a vector `f` fixed by the lifted integral subgroup, a lift `g` of the simple
  reflection `s_{k k'}` in that subgroup, the tame Hilbert pairing conditions, a
  uniformizer `π` and `‖χ_{k k'}(π)‖ < 1`), the family
  `y ↦ S_f(g⁻¹ x̃(y₀))` over `y ∈ F / 𝒪` has sum
  `(1 - q⁻¹ λ) / (1 - λ) · S_f(1)` with `λ = χ_{k k'}(π)`. The integrand
  `z ↦ S_f(g⁻¹ x̃(z))` is invariant under translation by `𝒪`: by `kpTransvectionLift_add`,
  `x̃(z + a) = x̃(z) x̃(a)`, and `x̃(a)` lies in the lifted integral subgroup for
  `a ∈ 𝒪` (`IsKPNormalizedIntegralSplitData.kpTransvectionLift_mem`), under which `f` is
  right invariant. The integrand is a shell function by the same three facts that
  `integral_scalarValue_inv_mul_kpTransvectionLift` uses: its value on `𝒪`, its vanishing
  on orders not divisible by `n`, and its values on orders `-n(j+1)`. So it is
  integrable by `integrable_of_shell`. The previous result with the Haar measure
  `Measure.addHaar` and the value of the integral give the sum after division by
  `m = μ(𝒪)`.

The value is the rank-one factor of Kazhdan and Patterson, *Metaplectic forms*,
Proposition I.2.4 (§I.2, printed pp. 62–65), for one simple reflection, without the Haar
mass `m`. At a finite place `v`, the cosets `y₀ + 𝒪_v` partition the local root coordinate `F_v`.
They are indexed by `F_v / 𝒪_v`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
