# Symmetries of the reduced building and of a rank-one apartment

Module `Langlands.Geometry.Building.RankOneBuildingSymmetry`, namespace
`Langlands.Geometry.Building.ValuationBuildingData`.

Two kinds of symmetry used to count chambers at vertices. The first is the action of `G(F)` on
building facets. The second is the action of `N(F)` on a rank-one apartment by reflections and
translations. The module states no target proposition.

## Translating building facets

For valuation building data `B` over a nonarchimedean local field:

- `B.facetTranslateEquiv g F` is the building facet `g · F` (`IsFacet.smul`), with
  `facetTranslateEquiv_val` and `facetTranslateEquiv_inv_apply` (`g⁻¹ · (g · F) = F`).
- `facetPrecedes_translate`: `F ≺ C` implies `g · F ≺ g · C`. The face relation
  `FacetPrecedes` is defined through a common translated apartment `h · A`, and `g · (h · A)` is
  `(g h) · A`.
- `smul_mem_buildingFacetClosure_translateFacet_iff`: `g · y` lies in the closure of `g · C` iff
  `y` lies in the closure of `C` (`buildingFacetClosure` is the union of the facets preceding
  `C`).
- `isChamber_translateFacet_iff`: `g · C` is a chamber iff `C` is (`IsChamber.smul`).
- `ncard_chambers_smul`: the number of chambers whose closure contains `g · y` equals the number
  of chambers whose closure contains `y`. The map `C ↦ g · C` is a bijection between the two
  sets.
- `isVertex_smul_iff`: `g · y` is a vertex iff `y` is.

## Reflections and translations of a rank-one apartment

Let the affine roots of `B` carry a rank-one chart `T` (`AffineRootSystem.RankOneChart`, module
`Langlands.Geometry.Building.RankOneChart`), and assume the apartment axioms.

- `RankOneChart.exists_normalizer_coord_reflection`: for every integer `m` there is
  `n ∈ N(F)` with `coord (n · z) = 2m − coord z` for all `z`. Proof:
  1. Some affine root `ψ` vanishes at coordinate `m` (`exists_apply_eq`); choose a coroot `v`
     (`exists_isCoroot`).
  2. The reflection `z ↦ −ψ(z) v + z` (`AffineRootSystem.affineReflection`) lies in the affine
     Weyl group. Every element of that group is the action of an element of the
     reflection-generated normalizer (`reflectionWeylHom_surjective`, which needs the rank-one
     factorization `rootRankOneFactorization` of the Library).
  3. Write `ψ = s (coord − m)`. Then `ψ̇(v) = 2` gives `s · coorḋ(v) = 2`, so the coordinate of
     the reflected point is `coord z − 2 (coord z − m)`.
- `RankOneChart.exists_normalizer_coord_translation`: for every integer `k` there is
  `n ∈ N(F)` with `coord (n · z) = coord z + 2k`. The product of the reflections at `1` and at
  `0` translates by `2`; take its `k`-th power.
