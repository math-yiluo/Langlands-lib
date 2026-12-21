# Chart integrals in the coordinates of centralizer chambers

Arthur's weight \(v_M(g)\) is the volume of the convex hull of the points
\(-H_P(g)\), \(P\in\mathcal P(M)\), projected to \(\mathfrak a_M^G\); in
the Library it is `arthurWeight` of the vertices `LocalParabolics.vertex`
(module `LocalVertices`). The volume depends on a Euclidean structure on
\(\mathfrak a_M^G\). Two
realizations of \(\mathfrak a_M^G\) that differ by a linear isometry give
the same volume for the induced Lebesgue measures.

The Library has two such realizations of the heights of the rational
parabolics with a given Levi:

- `Facet.Chart.integral` (module `FacetHeight`) realizes the heights of a
  chart `M` in the relative flat `t.relative e S U` through
  `Facet.Chart.project t e h U`, the inverse of the bijection `M.eval t e`
  followed by orthogonal projection.
- `CentralizerChambers.vertexMap` (module `CentralizerChambers`) realizes
  the heights of the ambient parabolics of centralizer chamber data `C` in
  `relativeSpace R' b`, through the coordinates `C.coord` followed by
  orthogonal projection. In these coordinates
  `CentralizerChambers.weight_vertex_map_mul` decomposes the weight
  (Waldspurger, *Endoscopie et changement de caractéristique : intégrales
  orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, p. 1807).

This module shows that the two realizations give the same weighted orbital
integral when they correspond under a linear isometry. Then the
decomposition of the weight in `CentralizerChambers` applies to the chart
integrals.

## Contents

- `LocalParabolics.weight_vertex_isometry`: let
  `π₁ : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V₁` and
  `π₂ : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V₂` be linear maps to
  finite-dimensional real inner product spaces with their Borel structures,
  and let `φ : V₁ ≃ₗᵢ[ℝ] V₂` be a linear isometry with `φ (π₁ H) = π₂ H` for
  all `H`. Then for every `g : rationalPoints G`,
  `arthurWeight volume (D.vertex π₂ g) = arthurWeight volume (D.vertex π₁ g)`.

  Proof: the vertices for `π₂` are the images under `φ` of those for `π₁`.
  A linear isometry carries `volume` to `volume`
  (`LinearIsometryEquiv.measurePreserving`), so `weightTransport` (with
  scale `1` and translation `0`) gives equal weights.

- `Facet.Chart.ChamberIsometry M t e h U C` (a structure): for
  `M : Chart S P`, `t : Transport R k`, `e : V ≃ₗ[ℝ] RealCocharacters D` with
  `h : Function.Bijective (M.eval t e)`, `U : Set D.I` and centralizer
  chamber data `C : CentralizerChambers N B' ψ j i' R' R₀ b a` whose ambient
  group is `G` with Levi `j : M.G ⟶ G` and integral model `N`, it consists
  of a linear isometry `isometry : relativeSpace R' b ≃ₗᵢ[ℝ] t.relative e S U`
  with `vertexMap_eq : ∀ H, isometry (C.vertexMap H) = M.project t e h U H`.
  It identifies the two Euclidean realizations of the heights.

- `Facet.Chart.integral_eq_vertexMap`: with `M`, `t`, `e`, `h`, `U` and `C`
  as above, let `φ : M.ChamberIsometry t e h U C`. Then for `z`, `hz`, an
  orbit measure `m` and a test function `f`,

  ```
  M.integral t e h U C.ambient z hz m f =
    weightedLieIntegral F (rationalPoints G) (Lie.targetMapLinear j F z) m.ν volume
      (C.ambient.vertices C.vertexMap _ hz) f
  ```

  The left side is the chart integral for the parabolics `C.ambient`. The
  right side is the same weighted Lie orbital integral with the vertices
  realized by `C.vertexMap`.

  Proof: unfold both sides to `arthurIntegral`. On each coset `gH`,
  `LocalParabolics.weight_vertices` replaces the weight of the descended
  vertices by the weight of `D.vertex π g`, for both realizations, and
  `LocalParabolics.weight_vertex_isometry`, applied to `φ.isometry` and
  `φ.vertexMap_eq`, identifies the two weights.

## Using the bridge

To apply `Facet.Chart.integral_eq_vertexMap` one supplies a
`ChamberIsometry`. The module does not construct one. In the simplest case the ambient space
`E` of `C` is the space `V` of the chart, `b` is `t.flat e S`,
`relativeSpace R' b` is `t.relative e S U`, and `C.coord` is the inverse of
`LinearEquiv.ofBijective (M.eval t e) h`. Then `C.vertexMap` and
`M.project t e h U` are the same orthogonal projection of the same
coordinates, and the field `isometry` is the identification of the two equal subspaces
(`LinearIsometryEquiv.ofEq`).

## Local instances

As in `FacetHeight`, the relative flat `t.relative e S U` and the quotients
`LeftQuotient H` carry their Borel σ-algebras as local instances, and so
does the ambient space `E` of `C`, as in `CentralizerChambers`.
