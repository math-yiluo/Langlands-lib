# Galois actions on apartments transported along a field tower

Let `k ⊆ ℓ ⊆ K` be a tower of fields, `G` a group scheme over `k` and `T` a
commutative group scheme over `k`. Base change of `G` to `K` can be computed
directly or through `ℓ`. This module compares the two Galois actions on
root-function families and apartments that the two presentations carry. It
then uses the comparison to feed the factorization of
`ScalarExtensionTower` with a map over `ℓ` whose target is the iterated base
change.

## The tower comparison

* `rationalPoints_map_towerBaseChangeIso_rationalExtend`: under the tower
  comparison `towerBaseChangeIso k ℓ K G` from `(G ×ₖ ℓ) ×_ℓ K` to `G ×ₖ K`,
  extension of a rational point of `G ×ₖ ℓ` from `ℓ` to `K` becomes
  `fieldEmbeddingSectionHom k ℓ K G`.
* `groupTowerIso_inv_eq_towerBaseChangeIso_hom` and
  `groupTowerIso_hom_eq_towerBaseChangeIso_inv`: the group tower isomorphism
  `groupTowerIso k ℓ K G` is the inverse of the tower comparison. Both
  morphisms into the pullback have the same two projections.
* `towerBaseChangeIso_square`: for `j : T → G`, the base change of `j` to `K`
  followed by the inverse tower comparison equals the torus tower isomorphism
  `torusTowerIso k ℓ K T` followed by the base change of `j` to `ℓ` and then
  to `K`. It is `torusTowerIso_square` restated through the previous
  identification.

## Galois actions

Let `σ` be an automorphism of `K` over `ℓ`, so that `σ.restrictScalars k` is
an automorphism of `K` over `k`. `RootFunctionFamily.transportEquiv` along
`torusTowerIso k ℓ K T` and the inverse tower comparison maps root-function
families for `T ×ₖ K` in `G ×ₖ K` to those for `(T ×ₖ ℓ) ×_ℓ K` in
`(G ×ₖ ℓ) ×_ℓ K`.

* `RootFunctionFamily.transportEquiv_tower_galoisAction` and its pointwise
  form `RootFunctionFamily.transportEquiv_tower_galoisAction_apply`: this
  transport carries the action `RootFunctionFamily.galoisAction k K T G` of
  `σ.restrictScalars k` to the action
  `RootFunctionFamily.galoisAction ℓ K (T ×ₖ ℓ) (G ×ₖ ℓ)` of `σ`. On
  characters this is `characterTowerEquiv_galoisRepresentation`. On rational
  points it is `towerBaseChangeIso_map_rationalConjugate`.
* `RootFunctionFamily.galoisAction_tower_fixed_iff`: a family is fixed by
  `σ.restrictScalars k` exactly when its transport is fixed by `σ`.

## Factoring through the iterated base change

The setting is the one of `scalarExtensionThroughSplitTower`: `ℓ/k` is finite
separable, `v` is a surjective discrete valuation of `k` with Henselian
valuation ring, `B` is building data for `G` over `k`, and `C` is building
data for `G ×ₖ ℓ` with the valuation `henselianExtensionValuation hv hH ℓ`.
`D` is apartment data for the base change of `j : T → G` to `K`, and
`D.transport` is its transport to the iterated base change along the
isomorphisms above.

The inputs are an injective map `F` from the reduced building of `B` to that
of `D` and an injective map `H` from the reduced building of `C` to that of
the transport of `D`, together with maps of apartments `α` from the apartment
of `B` to that of `D` and `β` from the apartment of `C` to that of the
transport of `D`. `F` commutes with the apartment inclusions via `α`, and `H`
commutes with them via `β`. `F` is equivariant for `rationalExtend k K G`.
`H` is equivariant for `rationalExtend ℓ K (G ×ₖ ℓ)`. The image of `α` is
fixed by every automorphism of `K` over `k`. The image of `β` is exactly the
set of points of the target apartment fixed by the automorphisms of `K` over
`ℓ`, for their action over `ℓ`.

* `towerTransportedEmbedding` composes `H` with the inverse of the
  reduced-building transport `D.reducedBuildingTransportEquiv`. Its
  equivariance for `fieldEmbeddingSectionHom k ℓ K G` comes from the first
  comparison above. Its apartment chart is `β` followed by the inverse
  apartment transport. The image of that chart is the set of points of `D`
  fixed by `σ.restrictScalars k` for every `σ` over `ℓ`, by
  `RootFunctionFamily.galoisAction_tower_fixed_iff`.
* `scalarExtensionThroughIteratedSplitTower` is
  `scalarExtensionThroughSplitTower` applied to `F` and
  `towerTransportedEmbedding`. It is a `FiniteSeparableBuildingExtension B ℓ`
  with target `C`.
* `scalarExtensionThroughIteratedSplitTower_comp`: composing its embedding
  with `H` gives the reduced-building transport of `F`.

The module does not construct `F` or `H`.

## Source

For a finite extension `ℓ/k`, Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach*, §7.9.2, constructs scalar extension for the building of a connected
reductive quasi-split group from an embedding of apartments. In the Galois
case, the image of the source apartment equals the fixed points of the target
apartment. The image of the full building lies in the fixed building and can
be a proper subset in the wildly ramified case (Remark 7.9.3). The fixed-set
hypotheses of this module therefore concern apartments only. Comparing the
extension maps from `k` and from `ℓ` to a common larger field `K` requires
identifying the Galois action of `Gal(K/ℓ)` on the building over `K` computed
from `G ×ₖ ℓ` with the restriction of the action of `Gal(K/k)` computed from
`G`. This module proves
that identification on root-function families. The identification of
`G ×ₖ K` with `(G ×ₖ ℓ) ×_ℓ K` is the standard transitivity of base change.

The first-projection calculation uses `StarActionFiniteStage.groupTowerIsoOf_inv_projection`.
