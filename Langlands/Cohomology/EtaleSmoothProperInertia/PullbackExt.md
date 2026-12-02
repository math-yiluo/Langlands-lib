# Bijectivity of étale cohomology pullback from bijectivity on `Ext` groups

The module `Langlands.Cohomology.EtaleSmoothProperInertia.PullbackExt` reduces
bijectivity of the Library's étale cohomology pullback
`cohomologyPullback f R q` (module `Langlands.Geometry.EtaleDerivedGlobalPullback`)
to a statement about `Ext` groups. It is internal and asserts no result from the
literature.

## Declarations

- `unitSheaf X R`: the constant sheaf `R_X` on the small étale site of `X`, as a
  sheaf of `R`-modules.
- `bijective_cohomologyPullback_app_of_isIso`: if the right derived global
  sections functor inverts the unit of the Library's derived inverse-image
  adjunction (`EtaleDerivedAdjunction.adjunction f R`) at `G[0]`, then
  `(cohomologyPullback f R q).app G` is bijective for every `q`.
- `bijective_cohomologyPullback_app_of_bijective_mapExactFunctor`: let
  `f : Z ⟶ X` and `G` a sheaf of `R`-modules on `X_ét`. If for every `m` the
  inverse image along `f` induces a bijection
  `Ext^m(R_X, G) ⟶ Ext^m(f^* R_X, f^* G)` (Mathlib's `Ext.mapExactFunctor`), then
  `H^q(X_ét, G) ⟶ H^q(Z_ét, f^* G)` is bijective for every `q`.

## Proofs

`bijective_cohomologyPullback_app_of_isIso`: in the Library,
`sheafDerivedPullback f R` at `G` is the right derived sections of the
adjunction unit followed by isomorphisms, and `cohomologyPullback f R q` is its
homology in degree `q` up to isomorphisms. So both are invertible, and an
isomorphism of modules is bijective.

`bijective_cohomologyPullback_app_of_bijective_mapExactFunctor`: global sections
`Sheaf.Γ` is right adjoint to the exact constant-sheaf functor
(`constantSheafΓAdj`), which sends `R` to `R_X`. By
`isIso_rightDerivedFunctorPlus_map_of_bijective` of
[DerivedPlusGeneratorDetection](../../CategoryTheory/DerivedPlusGeneratorDetection.md),
it suffices that composition with the unit is bijective on
`Hom(R_X[0]⟦n⟧, G[0])` in `D⁺` for every `n`. By `bijective_comp_unit_iff` this
is bijectivity of the derived inverse image `D⁺(f^*)` on these `Hom` sets. That
follows from the hypothesis on `Ext` by
`bijective_mapDerivedCategoryPlus_map_of_bijective_mapExactFunctor`.
