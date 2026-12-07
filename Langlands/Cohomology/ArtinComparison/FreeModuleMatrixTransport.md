# Transport of matrices and cokernel presentations of free sheaves of modules

Module `Langlands.Cohomology.ArtinComparison.FreeModuleMatrixTransport`, namespace
`Langlands.Cohomology.ArtinComparison`. It moves cokernel presentations of sheaves of modules
along functors between categories of sheaves of modules, and computes the transported matrix
entries for the two functors used in analytification:

- pullback along a morphism of ringed sites;
- restriction to a smaller open, `overMap`.

The content is internal to the Library and is built on Mathlib's `SheafOfModules.pullback`,
`pullbackObjUnitToUnit`, `unitToPushforwardObjUnit` and `overMap`.

## Additivity and cokernels

- `additive_of_isLeftAdjoint`: a left adjoint between preadditive categories with binary
  coproducts preserves binary biproducts, hence is additive.
- `additive_pushforward`: direct image of sheaves of modules along a continuous functor is
  additive. This applies to `overMap`, which is such a direct image.
- `isColimitCokernelCoforkOfIsos`: a cokernel cofork that is isomorphic to a colimit cokernel
  cofork, through isomorphisms of its three objects, is a colimit.

## Transport of presentations

`exists_isColimit_freeMat_map`: let `G` be an additive functor preserving finite coproducts and
cokernels, and let `η : unit S' ≅ G.obj (unit S)`. If `free K ⟶ free I ⟶ M` is a cokernel
presentation with matrix `Φ`, then every module `M'` with `M' ≅ G.obj M` has a cokernel
presentation with matrix `Φ.map (transportEnd G η)`. The proof applies `G` to the colimit
cofork, using Mathlib's `CokernelCofork.mapIsColimit`, and conjugates by the isomorphisms
`mapFreeIso` (see `mapFreeIso_freeMat`).

## Transported entries

- `transportEnd_pullback_scalarEnd`: let `ψ : S ⟶ F_* R` be a morphism of sheaves of rings
  along a final continuous functor `F`. Pullback, with `η` the inverse of
  `pullbackObjUnitToUnit ψ`, sends multiplication by a section `a` of `S` over a terminal
  object to multiplication by a section `b` of `R` over a terminal object. The section `b` must
  restrict on each `F(Y)` to `ψ` applied to `a|_Y`. The proof transposes along the adjunction
  between pullback and pushforward, which turns the claim into an equality of morphisms out of
  the unit. Such morphisms are compared through their values at `1`.
- `transportEnd_overMap_scalarEnd`: restriction along `Over.map f`, with Mathlib's
  `overMapUnitIso`, sends multiplication by a section over `Y` to multiplication by any section
  over `X` with the same restrictions.
