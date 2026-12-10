# Cartan section lifting on `ℂ^κ × Δ`

Module `Langlands.Analysis.SeveralComplex.CartanCube.Final`. The main theorem is in the namespace
`Langlands.Cohomology.ArtinComparison`, the auxiliary declarations in
`Langlands.Analysis.SeveralComplex.CartanCube`.

This module proves `ComplexCartanPolydiscSectionLiftingStatement` (module
`Langlands.Cohomology.ArtinComparison.ComplexCartanPolydiscSectionLifting`): for finite types
`κ`, `ι`, a point `c` of complex affine space `complexAffineSpaceOfCoordinates ι`, a radius
`r > 0`, and an epimorphism `p : G ⟶ F` of coherent sheaves of modules over the holomorphic
functions `complexHolomorphicRings` of the relative affine space
`affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)`, the map `p` is surjective on sections
over the inverse image of the polydisc `complexAffinePolydisc ι c r` under the projection
`affineSpaceOverProj`. This is Cartan's Theorem B in degree one, in its section-lifting form, on
the Stein manifold `ℂ^κ × Δ` (H. Cartan, Séminaire Cartan 1951/52, exposé XVIII, §4
Théorème B and §5 Corollaires 2–3, pp. 18-7–18-9, and exposé XIX, §2 and §§4–5; Gunning–Rossi,
*Analytic functions of several complex variables*, §VIII.A, Theorems 14–15, pp. 243–244).

## Results

- `complexCartanPolydiscSectionLifting : ComplexCartanPolydiscSectionLiftingStatement`.
- `smooth_affineSpaceOver_complexAffineSpace`: an instance stating that
  `affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)` is smooth over `Spec ℂ`, for finite
  `κ` and `ι`.
- `exists_lift_of_chart`: let `c : HolChart P σ` be a holomorphic chart whose domain `c.Y` is
  the union of cubes `C m` with `(C m).toSet ⊆ interior (C (m+1)).toSet` and
  `(C m).toSet ⊆ c.Y`, and assume `OkaProperty (stdHol (σ → ℂ))`. Then every epimorphism
  `p : G ⟶ F` of coherent sheaves of modules over `holR P` is surjective on sections over
  `c.Φ c.Y`.
- `relAffinePolyEquiv κ ι`: the polynomial coordinates `relPolyEquiv κ
  (complexAffineCoordinateAlgEquiv ι)` of the relative affine space, in the variables `κ ⊕ ι`.
- `stripChart c₀ hr`: the polynomial chart `holChartOfPoly (relAffinePolyEquiv κ ι)` precomposed
  with the strip coordinates `stripMap c₀ r : stripSet → polySet c₀ r` (module `StripChart`);
  its domain is `stripSet` (`stripChart_Y`).
- `stripChart_Φ_Y`: for `c₀ = complexAffineCoordinateHomeomorph ι c` and `r > 0`, the strip
  chart covers exactly the inverse image of `complexAffinePolydisc ι c r` under the projection.

## Proofs

- `smooth_affineSpaceOver_complexAffineSpace`: the structure morphism is the composite of the
  projections `𝔸(κ; 𝔸(ι; Spec ℂ)) → 𝔸(ι; Spec ℂ) → Spec ℂ` and an identity, each smooth by
  Mathlib's instances for affine space over a base and for compositions.
- `exists_lift_of_chart`: transport `G`, `F` and `p` along the chart (`HolChart.T`,
  `HolChart.homT`). The transported sheaves are coherent over `c.Y` (`HolChart.coherent_T`) and
  the transported morphism is locally surjective over `c.Y` (`HolChart.locSurj_homT`), so
  `exists_lift_of_exhaustion` lifts every section over `c.Y`; sections of the transported
  sheaves over `c.Y` are the sections of the original sheaves over `c.Φ c.Y`.
- `stripChart_Φ_Y`: by `HolChart.Φ_Y` and `precomp_range`, the image of the domain is the set of
  points whose polynomial coordinates lie in `polySet c₀ r`, i.e. whose base coordinates `inr j`
  satisfy `‖x_j - c₀ j‖ < r`. The base coordinates are the coordinates of the projection
  (`polyCoord_relPolyEquiv_inr`), which are those given by `complexAffineCoordinateHomeomorph`
  (`complexAffineCoordinateHomeomorph_apply`), and the ball for the supremum metric is described
  coordinatewise by `dist_pi_lt_iff`.
- `complexCartanPolydiscSectionLifting`: the relative affine space is affine and smooth with
  polynomial global functions `relAffinePolyEquiv κ ι`, so `okaProperty_of_poly` gives Oka's
  property for `ℂ^(κ ⊕ ι)`. Rewrite the open set of the statement by `stripChart_Φ_Y` and apply
  `exists_lift_of_chart` to the strip chart with the cubes `stripCube m`
  (`stripCube_subset_interior`, `stripCube_subset_stripSet`, `exists_mem_stripCube`).
