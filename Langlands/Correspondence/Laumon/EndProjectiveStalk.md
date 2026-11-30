# The local rings of the projective line at the ends

The module `Langlands.Correspondence.Laumon.EndProjectiveStalk` studies the points of
`ℙ¹ = ProjectiveLine (Spec κ)` reached by the end traits of `Langlands.Correspondence.Laumon.Traits`.

## The end point and its local ring

- `endProjectivePoint κ e`: the image of the closed point of the end trait under
  `endTraitToProjectiveLine κ e`.
- `endStalkHom κ e : 𝒪_{ℙ¹, endProjectivePoint κ e} →+* endRing κ`: the local homomorphism
  `Scheme.stalkClosedPointTo (endTraitToProjectiveLine κ e)`.
- `stalkClosedPointTo_endTraitToChart_germ`: the chart coordinate of the affine line takes the
  value `t = endUniformizer κ e` at the closed point of the end trait (through
  `isoSpecPolynomial_inv_appTop_lineCoordinate` and `Scheme.germ_stalkClosedPointTo_Spec`).
- `exists_endStalkHom_eq_endUniformizer`: some element of the maximal ideal of `𝒪_{ℙ¹, e}` maps to
  `t`; it is the germ of the chart coordinate, transported along the stalk isomorphism of the open
  chart (`ProjectiveLine.affineChart` at `0`, `infinityChart` at `∞`).
- `not_map_maximalIdeal_le_sq`: hence the image of the maximal ideal is not inside the square of
  the maximal ideal of `endRing κ`, since `t` is irreducible (`irreducible_endUniformizer`).

## The end ring and the end field

- `endRingAlgebra`: the algebra structure of the subring `endRing κ` of `endField κ`
  (Mathlib's `Algebra.ofSubsemiring`, named because instance search does not find it quickly).
- `isFractionRing_endRing`: `endField κ` is the fraction field of `endRing κ`: an element `z` is
  `(t ^ N z) / t ^ N`, and `t ^ N z` is a power series for `N` at least minus the order of `z`
  (`exists_ofPowerSeries_eq_of_order_nonneg`).
- `mem_endRing_of_isIntegral`: an element of `endField κ` integral over `endRing κ` lies in
  `endRing κ` (a discrete valuation ring is integrally closed).

## The points of `ℙ¹`

- `endTraitToChart_closedPoint_not_mem_basicOpen`: the closed point of the end trait does not lie
  on `𝔾_m` in the chart, since `t` is not a unit.
- `endProjectivePoint_infinity`: the point of the end `∞` is the point at infinity
  `ProjectiveLine.infinity`: it does not lie on the affine chart
  (`ProjectiveLine.infinityChart_preimage_opensRange_affineChart`), whose complement is that point
  (`ProjectiveLine.compl_opensRange_affineChart_eq_singleton`).
- `eq_of_not_mem_basicOpen`, `eq_endTraitToChart_zero_of_not_mem_basicOpen`: a point of the affine
  line outside `𝔾_m` corresponds to a prime of `κ[X]` containing `X`, which is `(X)`.
- `mem_range_or_eq_endProjectivePoint`: every point of `ℙ¹` lies on `𝔾_m` (embedded by the affine
  chart) or is the point of the end `0` or of the end `∞`.
