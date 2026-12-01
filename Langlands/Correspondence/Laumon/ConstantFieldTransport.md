# Weil sheaves under a finite extension of the constant field

Module `Langlands.Correspondence.Laumon.ConstantFieldTransport`, namespace
`Langlands.Henniart.Laumon`. A smooth integral curve `C` over a finite field `k₀` need not be
geometrically connected; it is geometrically connected over the algebraic closure `k'` of `k₀` in
its function field, at least after shrinking `C` to an affine open. weil-conjectures compares
Weil sheaves relative to `k₀` and relative to `k'` on a scheme `V` lying over both (compatibly,
`hc : (V → Spec k') ≫ (Spec k' → Spec k₀) = (V → Spec k₀)`, with `[k' : k₀] = m + 1`) through the
first piece of the cyclic decomposition of `V ×_{k₀} k̄`: the functor
`WeilSheaf.constantFieldFunctor hc hm` pulls the underlying sheaf back along
`ProEtaleWeilSheaf.pieceMap hc 0 : V ×_{k'} k̄' ⟶ V ×_{k₀} k̄`. This module proves the facts about
this functor that are needed to transport stalk dimensions and lissity of direct images from
`k'` to `k₀`. They are used in `Langlands.Correspondence.Laumon.CurveBoundaryLisse`.

## Smoothness

- `smoothOfRelativeDimension_of_comp_of_formallyUnramified`: if `c ≫ g` is smooth of relative
  dimension `n` and `g` is formally unramified and locally of finite type, then `c` is smooth of
  relative dimension `n`. The graph `X ⟶ X ×_Z Y` of `c` is a base change of the diagonal of `g`,
  hence an open immersion (`pullback_lift_diagonal_isPullback`), and `c` is the graph followed by
  the projection `X ×_Z Y ⟶ Y`, a base change of `c ≫ g`; relative dimensions add (`0 + n`).
  This is applied with `g : Spec k' ⟶ Spec k₀`, to see that a curve smooth of relative
  dimension one over `k₀` is smooth of relative dimension one over `k'`.

## Stalks

- `geometricStalkDimension_upperStar` from `GenericRankUpperStarIso`: the geometric stalk of `g^* H` at a point `t` has the
  dimension of the geometric stalk of `H` at `t ≫ g` by functoriality of pullback.
- `finrank_stalk_eq_of_carrierIso`: two Weil sheaves whose underlying `ℓ`-adic sheaves are
  isomorphic have stalks of the same dimension at every closed point. Both stalks are geometric
  stalks of the underlying sheaves at one geometric point over the closed point
  (`finrank_stalk_eq_finrank_stalkObj`, module `StalkDimensionBaseChange`).
- `finrank_stalk_constantFieldFunctor`: the stalk of the first piece of a Weil sheaf `M` at a
  closed point `x` has the dimension of the stalk of `M` at `x`. The stalk of the first piece is
  the geometric stalk of `M`'s underlying sheaf at the image under `pieceMap hc 0` of a geometric
  point of `V ×_{k'} k̄'` over `x`; reparametrized by the isomorphism `Spec k̄ ≅ Spec k̄'`
  (`algebraicClosureAlgEquiv`) this is a geometric point of `V ×_{k₀} k̄` over `x`
  (`ProEtaleWeilSheaf.pieceMap_comp_geometricFiberProj`), so
  `finrank_stalk_eq_finrank_stalkObj` and `geometricStalkDimension_iso_comp` apply.

## Lissity

- `isLisse_constantFieldFunctor`: the first piece of a lisse Weil sheaf is lisse (pullback of a
  lisse sheaf).
- `isLisse_of_isLisse_constantFieldFunctor`: conversely, a Weil sheaf relative to `k₀` whose
  first piece is lisse is lisse (weil-conjectures'
  `ProEtaleWeilSheaf.isAdicLisseSheaf_of_constantFieldFunctor`).

## Pullbacks and direct images

Let `φ : U ⟶ V` be a morphism over `k₀` and over `k'`, and `hcU`, `hcV` the compatibilities of
the structure morphisms of `U` and `V`.

- `pieceMap_comp_geometricFiberMap`: `pieceMap hcU 0 ≫ φ_{k̄} = φ_{k̄'} ≫ pieceMap hcV 0`, checked
  on the two components of the geometric fibre (`Scheme.Hom.geometricFiber_hom_ext`).
- `isPullback_pieceMap_geometricFiberMap`: this square is cartesian. Composed with the
  projections to `U` and `V` it becomes the base change square of `φ` along `V ×_{k'} k̄' ⟶ V`,
  and the lower square is the base change square of `φ` along `V ×_{k₀} k̄ ⟶ V`; both are
  cartesian (`Scheme.Hom.isPullback_geometricFiberMap`), so the upper square is cartesian
  (`IsPullback.of_bot`).
- `constantFieldFunctorUpperStarCarrierIso`: the underlying sheaves of the first piece of
  `φ^* N` and of `φ^*` of the first piece of `N` are isomorphic, both being pullbacks of the
  underlying sheaf of `N` along the two equal composites above.
- `constantFieldFunctorDirectImageCarrierIso`: for a quasi-compact open immersion `φ` and `V`
  locally of finite type over `k₀` and over `k'`, the underlying sheaves of the first piece of
  `φ_* M` and of `φ_*` of the first piece of `M` are isomorphic. The isomorphism is the base
  change map (`ProEtale.adicBaseChangeMap`) of the cartesian square
  `isPullback_pieceMap_geometricFiberMap`, invertible by
  `ProEtale.isIso_adicBaseChangeMap_of_isPullback`.
- `finrank_stalk_directImage_constantFieldFunctor`: hence `φ_*` of the first piece of `M` and
  `φ_* M` have stalks of the same dimension at every closed point of `V`
  (`finrank_stalk_eq_of_carrierIso` and `finrank_stalk_constantFieldFunctor`).
- `isLisse_upperStar_directImage_of_constantFieldFunctor`: let moreover `ψ : W ⟶ V` be a morphism
  over `k₀` and over `k'`. If `ψ^* φ_*` of the first piece of `M` is lisse, then `ψ^* φ_* M` is
  lisse. The two isomorphisms above identify the underlying sheaf of the first piece of
  `ψ^* φ_* M` with that of `ψ^* φ_*` of the first piece of `M`; then
  `isLisse_of_isLisse_constantFieldFunctor` applies.
