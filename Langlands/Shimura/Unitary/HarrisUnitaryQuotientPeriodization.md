# Periodization of smooth functions on the norm-one group

Let `G¹ = HarrisUnitaryGroup n I d` be the norm-one Harris group with its exponential charts
(`isExpLieAlgebra_of_isClosed`, model space `HarrisUnitaryLieModel n I d`), let `Δ` be a
subgroup, `q : G¹ → Δ \ G¹` the projection to left cosets and
`S∞ = harrisUnitarySmoothQuotient n I d Δ` the smooth functions on the quotient. This module
provides the elementary tools for passing between smooth functions on `G¹` and on `Δ \ G¹`.

## Smooth functions on the quotient

- `mem_harrisUnitarySmoothQuotient_iff`: `F ∈ S∞` exactly when the pullback `F ∘ q` is smooth
  (`ContMDiff`) for the exponential charts of `G¹`. The forward direction is
  `contMDiff_harrisUnitarySmoothQuotient_pullback`; the converse composes `F ∘ q` with the smooth
  map `Y ↦ exp(Y) x`.
- `harrisUnitarySmoothQuotient_mul_mem`, `harrisUnitarySmoothQuotient_const_mem`,
  `harrisUnitarySmoothQuotient_star_mem`: `S∞` contains the constants and is closed under
  products and complex conjugation.

## Bump functions and periodization

- `exists_harrisUnitaryBump`: every neighbourhood of a point `x` of `G¹` contains the closed
  support of a smooth compactly supported `b ≥ 0` with `b x = 1` (Mathlib's
  `SmoothBumpFunction`).
- `locallyFinite_harrisUnitaryTranslates`, `hasFiniteSupport_harrisUnitaryTranslates`: for a
  discrete `Δ` and compactly supported `f`, the supports of the left translates
  `g ↦ f(γ g)`, `γ ∈ Δ`, form a locally finite family. Near a point with compact
  neighbourhood `U`, only the `γ` in the compact set `supp f · U⁻¹` contribute, and a compact
  subset of the closed discrete subgroup `Δ` is finite.
- `harrisUnitaryTranslateSum` and `harrisUnitaryPeriodization`: the sum
  `g ↦ ∑_{γ ∈ Δ} f(γ g)` (a `finsum`) and its descent `Δ g ↦ ∑_{γ ∈ Δ} f(γ g)` to the
  quotient. The sum is invariant under left translation by `Δ`
  (`harrisUnitaryTranslateSum_mul`), and `harrisUnitaryPeriodization_mk` evaluates it on cosets.
- `contMDiff_harrisUnitaryTranslateSum`, `harrisUnitaryPeriodization_mem`: the sum of the
  translates of a smooth compactly supported function is smooth, because the family is locally
  finite (`contMDiff_finsum`). Its periodization therefore lies in `S∞`.

## Consequences

- `exists_harrisUnitarySmoothQuotient_ne`: for discrete `Δ`, smooth functions separate the
  points of `Δ \ G¹`. Given cosets `Δ x ≠ Δ y`, take a bump at `x` supported off the closed
  coset `Δ y` (the quotient is Hausdorff, `leftQuotient_t2Space`). Its periodization is at least
  `1` at `Δ x` and vanishes at `Δ y`.
- `exists_harrisUnitaryCutoff`: if moreover `Δ \ G¹` is compact, there is a smooth compactly
  supported `β ≥ 0` on `G¹` with `∑_{γ ∈ Δ} β(γ g) = 1` for every `g`. The images of the open
  supports of bumps at all points cover the compact quotient. A finite subcover gives a
  smooth compactly supported `β₀ ≥ 0` whose translate sum `P` is everywhere positive, and
  `β = β₀ / P` works because `P` is left `Δ`-invariant.

This is the standard construction of Poincaré series and of a smooth partition of unity
subordinate to a cocompact discrete subgroup. Borel–Wallach, *Continuous cohomology, discrete
subgroups, and representations of reductive groups*, 2nd ed. (2000), uses such functions in
Chapter VII.
