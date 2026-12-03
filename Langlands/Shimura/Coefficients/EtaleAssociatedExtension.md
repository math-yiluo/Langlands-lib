# Associated sheaves of torsors extended along a morphism

The module concerns the Library's associated sheaf
`(etaleAssociatedFunctor X Y).obj M` on the small étale site of a scheme `X`,
built from an action `Y` of a group `G` on an étale `X`-scheme and a module
representation `M` of `G` over a commutative ring `R` (the invariants of the
constant sheaf of `M` twisted by `Y`).

## Results

* `associated_nsmul_id_eq_zero`: for a site with binary products, an integer
  `N` with `N • 𝟙 = 0` on a sheaf with `G`-action `F` also kills the
  associated invariant sheaf `associated J Y F`. The associated sheaf is a
  subobject of the product sheaf through the monomorphism `inclusion J Y F`,
  and the product sheaf functor is additive (the Library's
  `productSheaf_additive`), so it sends `N • 𝟙` to `N • 𝟙`.
* `etaleAssociated_nsmul_id_eq_zero`: the étale case, for an integer killing
  the module `M.V`; the constant sheaf functor is additive.
* `etaleAssociated_isFiniteLocallyConstant`: if `Y` is a finite geometric
  torsor and `M.V` is finite, the associated sheaf is finite locally constant
  (`IsFiniteLocallyConstantEtaleSheaf`). On the surjective étale cover
  `Y.V`, the Library's splitting `etaleTorsorSectionSplitting` trivializes the
  associated sheaf to the constant sheaf of `M.V`
  (`constantAssociatedTrivializationOfSplitting`), and
  `isFiniteLocallyConstantEtaleSheaf_of_overPullbackIso` concludes.
* `etaleAssociatedInverseImageIso`: let `j : X ⟶ 𝒳`, let `T` and `P` be
  finite geometric `G`-torsors on `𝒳` and on `X`, and let
  `a : P ⟶ j^* T` be a morphism of `G`-objects into the pullback torsor
  (`etaleTorsorPullbackFunctor j G`). Then, for every representation `M`,

  `(inverseImage j R).obj ((etaleAssociatedFunctor 𝒳 T).obj M) ≅
    (etaleAssociatedFunctor X P).obj M`.

  It is the composite of the Library's `inverseImageConstantAssociatedIso`
  (inverse image of the associated sheaf of `T` is the associated sheaf of
  `j^* T`) with the cross-cover comparison `etaleCrossCoverMap` along `a`,
  which is an isomorphism by `etaleAssociatedCoverComparison`. `resIdHom`
  views `a` as a morphism into the restriction of `j^* T` along the identity
  of `G`, the form that comparison takes.

## Origin

This is derived from the Library's construction of coefficient sheaves from
torsors. Mathematically it is the standard fact that the locally constant
sheaf attached to a torsor and a representation is compatible with pullback
and depends on the torsor only up to isomorphism; a morphism of torsors under
the same finite group is automatically an isomorphism, which is why a
morphism `a` suffices.
