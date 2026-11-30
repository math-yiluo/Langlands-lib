# Rank-one charts of apartments

Module `Langlands.Geometry.Building.RankOneChart`, namespace `Langlands.Geometry.Building`.

When the affine root system of an apartment has rank one, the apartment is a real line and the
affine root hyperplanes form a discrete set of points. If, after an affine change of coordinate,
these points are exactly the integers, then the facets are the integers and the open unit
intervals between them, and every chamber has two vertices. This is the shape of the buildings
of groups of relative rank one, for instance the tree of the quasi-split `SU_3` in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §3.2(f) (printed p. 156). This
module records that combinatorics for an arbitrary set of affine functions with such a
coordinate, and applies it to the reduced building of valuation building data. These are
supporting lemmas; the module states no target proposition.

## The structure

For a real affine space `A` with direction `V` and a set `Ψ : Set (A →ᵃ[ℝ] ℝ)`,
`AffineRootSystem.RankOneChart Ψ` bundles

- an affine map `coord : A →ᵃ[ℝ] ℝ` that is bijective (`coord_bijective`, with
  `coord_injective`, `coord_surjective`);
- `apply_eq`: every `ψ ∈ Ψ` has the form `z ↦ s · (coord z − m)` for some real `s ≠ 0` and some
  integer `m`;
- `exists_apply_eq`: for every integer `m` some `ψ ∈ Ψ` has this form with this `m`.

So the zero sets of the elements of `Ψ` are exactly the points with integral coordinate. The
definition asks nothing about the slopes `s`; in applications they are the values of a root on
the direction of the line.

## Facets in coordinates

In namespace `AffineRootSystem.RankOneChart`, for a chart `T` (the facet notions `facetRel`,
`facet`, `facetClosure`, `IsVertex`, `IsChamber`, `IsFacet` are those of the Library's affine
root systems: two points are in the same facet when every `ψ ∈ Ψ` has the same sign at both):

- `forall_apply_ne_zero_iff`: a point lies on no zero set of `Ψ` iff its coordinate is not an
  integer.
- `facetRel_iff`, `mem_facetClosure_iff'`: the facet relation and the closed facet are
  described by the signs of `coord − m` for `m ∈ ℤ`. The proofs replace each `ψ` by
  `s · (coord − m)` and cancel the nonzero factor `s` (`RankOneChartReal.sign_mul_eq_sign_mul_iff`,
  `RankOneChartReal.sign_mul_eq_zero_iff`).
- `facet_eq_singleton`, `facetClosure_eq_singleton`: the facet and the closed facet of a point
  with integral coordinate are that point.
- `mem_facet_iff`, `mem_facetClosure_iff`: for a point `x` with non-integral coordinate `t`, the
  facet of `x` is the set of points with coordinate in `(⌊t⌋, ⌊t⌋ + 1)`, and its closure the set
  with coordinate in `[⌊t⌋, ⌊t⌋ + 1]`. The sign profile of a real with respect to the integers
  is constant on each open unit interval (`RankOneChartReal.sign_sub_eq_of_mem_Ioo`) and
  determines that interval for a non-integer (`RankOneChartReal.mem_Ioo_floor_of_sign_sub_eq`,
  which reads off the signs at `⌊t⌋` and `⌊t⌋ + 1`).
- `isVertex_iff`: the vertices (points whose facet is a singleton) are exactly the points with
  integral coordinate. A point with non-integral coordinate `t` is not a vertex, since the point
  with coordinate `(⌊t⌋ + t)/2` lies in its facet.
- `isChamber_iff`: the chambers are exactly the sets `coord⁻¹' (n, n + 1)` for `n ∈ ℤ`.
- `isFacet_iff`: every facet is a singleton `{z}` at a vertex `z`, or a chamber.
- `facetClosure_vertices_eq_pair`: for `x` with non-integral coordinate `t` and points `a`, `b`
  with coordinates `⌊t⌋` and `⌊t⌋ + 1`, the vertices in the closed facet of `x` are exactly `a`
  and `b`.

## Chambers of the reduced building

In namespace `ValuationBuildingData`, for a nonarchimedean local field `F`, a group scheme `G`
over `F` and valuation building data `B` for `G`:

- `apartmentMap_injective'`: the map from the apartment of `B` to its reduced building is
  injective (the Library's `apartmentMap_injective`, applied with the reductivity and the
  maximal split torus of `B`).
- `RankOneChart.ncard_vertices_of_isChamber`: if `B` satisfies the apartment axioms
  (`B.SatisfiesApartmentAxioms`) and its affine roots `B.affineRoots` carry a rank-one chart,
  then for every building facet `C` that is a chamber (`B.IsChamber C.val`), the set of
  vertices of the reduced building lying in the closure `B.buildingFacetClosure C` has exactly
  two elements.

  Proof: a chamber is `g · facet(x)` for a point `x` of the apartment on no root hyperplane. The
  Library's `buildingFacetVertices_eq_image` identifies its vertex set with the image under the
  translated apartment map `z ↦ g · z` of the vertices in the closed facet of `x`; these are the
  two points `a`, `b` with coordinates `⌊coord x⌋` and `⌊coord x⌋ + 1`
  (`facetClosure_vertices_eq_pair`). Their images are distinct because the translated apartment
  map is injective (`translatedApartmentMap_injective`).
