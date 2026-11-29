# Lisse sheaves on `𝔾_m` pulled back from the ground field

Module `Langlands.Correspondence.Laumon.GmConstantSheaves`, namespace
`Langlands.Henniart.Laumon`.

- `puncturedEndToLine_comp_structure` and `puncturedEndToGm_comp_gmStructure`: the punctured end
  trait at `e` maps to `Spec k` through `𝔸¹` and through `𝔾_m` by its structure morphism
  `puncturedEndToBase k e`. weil-conjectures's `affineLine.isoSpecPolynomial_inv_over` reduces
  this to the constants `k → k[X] → endField k`.
- `lisseUpperStarCompIso`: for `f ≫ g = h`, the pullback of a lisse sheaf along `g` and then `f`
  is isomorphic to its pullback along `h` (weil-conjectures's `adicUpperStarComp` and
  `adicUpperStarCongr`, through the full subcategory of lisse sheaves).
- `rep_upperStar_gmStructure_of_mem_gmGeometricSubgroup`: let `L` be a lisse sheaf on `Spec k`.
  The geometric fundamental group `gmGeometricSubgroup k t` acts trivially on the stalk at `t` of
  the pullback of `L` to `𝔾_m`. By `isCompatible_universalLisseMonodromy` for `gmStructure k`,
  an element acts on this stalk through its image in `π₁(Spec k)`, which is trivial on the
  geometric subgroup by definition.
- `fieldMonodromyEquivUpperStarGmStructure`: the local monodromy at `e` of the pullback of `L`
  to `𝔾_m` is equivalent to the field monodromy of the pullback of `L` along
  `puncturedEndToBase k e`. The isomorphism `lisseUpperStarCompIso` is mapped by
  `fieldMonodromyFunctor`.

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
