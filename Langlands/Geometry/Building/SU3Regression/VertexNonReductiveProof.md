# The quasi-split `SU_3`: non-reductive special fibres at vertices

Module `Langlands.Geometry.Building.SU3Regression.VertexNonReductiveProof`, namespace
`Langlands.Geometry.Building`.

This module proves `SU3VertexNonReductiveStatement` (module
`Langlands.Geometry.Building.SU3Regression.DepthZeroStatements`) for KP building data `D` of
`G = HermitianRoot.SchemeModel.groupScheme F E H w hw`, the quasi-split `SU_3` of a separable
quadratic extension `E/F`, satisfying `D.SatisfiesGroupAxioms`:

- `su3_not_isConnectedReductive_of_not_mem_orbit`: if `x₀` is an unramified base point
  (`D.base.IsUnramifiedSU3BasePoint x₀`) and the building facet `x` contains a point `y`
  outside the `G(F)`-orbit of `D.base.apartmentMap x₀`, then
  `¬ IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre`. The proof does
  not use the hypothesis that `E/F` is unramified, only the base point.
- `su3_not_isConnectedReductive_of_isRamified`: if `E/F` is ramified
  (`IsRamifiedLocalQuadratic F E`), the same conclusion holds for every building facet `x` that
  contains a point `y`.
- `su3VertexNonReductive : SU3VertexNonReductiveStatement.{u}`. The vertex hypothesis
  `D.base.IsVertex y` of the statement is not needed. Only `y ∈ x.val` is used.

The mathematics is that of Kaletha–Prasad, Corollary 3.2.6 and Theorem 9.9.3(1). The facets
of the statement are not hyperspecial, so their parahoric models are not reductive. The proof
uses a root count rather than the dimension count recalled in `RootsAndBuilding.md`.

## Proof

Both cases start from
`KPBuildingDatum.relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive` (module
`Langlands.Geometry.Building.DepthZero.ReductiveSpecialFibreRoots`). If the neutral special fibre
at `x` is connected reductive, then for a presentation `x.val = g · Fa` with `Fa` a facet of the
apartment (the membership `x.2 : D.base.IsFacet x.val`), every relative root `b` is
`ψ.linear = rootForm b` for some affine root `ψ` vanishing on `Fa`. Write `y = g · z` with
`z ∈ Fa`. An affine function satisfies `ψ(z) = ψ.linear (z - x₀) + ψ(x₀)` (`affine_apply_eq`).

*Unramified base point.* `su3RelativeRoots` gives a character `a` with
`Φ(S, G) = {a, -a, 2a, -2a}`. Take `ψ` an affine root with derivative `a` vanishing on `Fa`. As
`x₀` is an unramified base point, `ψ(x₀) = n` for an integer `n`. So `rootForm a (z - x₀) = -n`,
and in the chart `unramifiedSU3Chart` with coordinate `2 · rootForm a (· - x₀)`
(`unramifiedSU3Chart_coord`), `z` has the even coordinate `-2n` and `x₀` has coordinate `0`.
`RankOneChart.exists_normalizer_coord_translation` gives `t ∈ N(F)` acting by
`coord ↦ coord - 2n`. So `t · x₀ = z` by injectivity of the coordinate, and
`y = g · z = (g t) · x₀` (`normalizer_smul_apartmentMap`). This contradicts the hypothesis that
`y` is outside the orbit.

*Ramified case.* `su3AffineRoots` gives `a` with `Φ(S, G) = {a, -a, 2a, -2a}` and a ramified
base point `x₀` for `a`. Take affine roots `ψ₁` with derivative `a` and `ψ₂` with derivative
`2a`, both vanishing on `Fa`. By `IsRamifiedSU3BasePoint`, `ψ₁.linear = rootForm b₁` and
`ψ₂.linear = rootForm b₂` with relative roots `b₁`, `b₂`, each with one of two alternatives.

- If `b₁ = ±2a`, then `rootForm b₁ = ±2 • rootForm a`, while `rootForm b₁ = 1 • rootForm a`.
  Since `rootForm a` is surjective (`rootForm_bijective_of_relativeRoots_eq`), the scalars
  agree (`smul_eq_smul_of_surjective`), which is false. So the alternative `b₁ = ±a` holds and
  `ψ₁(x₀) = n₁ / 2`.
- In the same way, the alternative `b₂ = ±a` would give `±1 = 2`, so `ψ₂(x₀) = n₂ + 1/2`.

Evaluating at `z` gives `0 = rootForm a (z - x₀) + n₁ / 2` and
`0 = 2 · rootForm a (z - x₀) + n₂ + 1/2`, so `2 n₁ = 2 n₂ + 1` in `ℤ`. This is impossible by
parity.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732` (PDF page = printed page
  + 31): §3.2(c), the affine roots of the quasi-split `SU_3` with Corollary 3.2.6 (printed
  pp. 152–153, PDF 183–184); §3.2(f), the hyperspecial vertices (printed p. 156, PDF 187);
  Axiom 4.1.22 (printed pp. 163–165, PDF 194–196); Theorem 9.9.3(1) (printed p. 380, PDF 411).
