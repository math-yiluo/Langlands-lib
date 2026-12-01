# Affine-chart Weil restriction along the identity extension

This module proves that the glued Weil restriction
`affineChartWeilRestriction A A Z` along the identity algebra `A → A` is
canonically isomorphic to `Z`. In S. Bosch, W. Lütkebohmert and
M. Raynaud, *Néron models*, Springer, 1990, §7.6 (registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`), Weil restriction along
`S' = S` is the identity because `T ×_S S = T`. The book uses this
implicitly when, in the proof of Proposition 5 (printed pp. 195–196, PDF
pp. 202–203), it computes the restriction along a disjoint union of copies
of `S` as a fibre product of the factors. This module supplies that
identification for the glued schemes of the Library, where the test pullback
along `Spec.algebraMap A A` is the literal pullback along a morphism equal,
but not definitionally equal, to the identity.

## Pullback along an endomorphism equal to the identity

Let `S` be a scheme and `s : S ⟶ S` with `hs : s = 𝟙 S`.

- `selfPullbackLift s hs T`: for `T` over `S`, the morphism over `S` from
  `T` to `(Over.pullback s).obj T` given by `pullback.lift (𝟙 T.left) T.hom`.
  Its composite with the first projection is the identity
  (`selfPullbackLift_left_fst`).
- `selfPullbackLift_isIso`: this morphism is an isomorphism. After
  substituting `hs`, its underlying scheme morphism has the isomorphism
  `pullback.fst T.hom (𝟙 S)` as a left inverse, so it is an isomorphism.
  `Over.forget` reflects isomorphisms.
- `selfPullbackLift_natural`: the lifts are natural:
  `p ≫ selfPullbackLift s hs T' = selfPullbackLift s hs T ≫ (Over.pullback s).map p`.
  Both sides agree after composing with the two pullback projections.
- `selfPullbackLift_comp_isIso`: let `c : (Over.pullback s).obj W ⟶ Z`, and
  suppose that `p ↦ (Over.pullback s).map p ≫ c` is bijective from
  `T ⟶ W` for every `T`. Then `selfPullbackLift s hs W ≫ c` is an
  isomorphism. By naturality, composing with it is the bijection above
  followed by composition with the isomorphism `selfPullbackLift s hs T`.
  So it induces bijections on all morphism sets into it, and
  `isIso_of_yoneda_map_bijective` applies.

## The Weil restriction

- `specAlgebraMap_self A`: `Spec.algebraMap A A = 𝟙 (Spec A)`, since the
  structure map of `A` over itself is the identity ring map.

Let `Z` be a scheme over `Spec A` whose structure morphism is locally of
finite type.

- `affineChartWeilRestrictionSelfHom A Z`: the composite of
  `selfPullbackLift` for `Spec.algebraMap A A` with the Library's counit
  `affineChartWeilRestrictionCounit A A Z`. It is a morphism
  `affineChartWeilRestriction A A Z ⟶ Z` over `Spec A`.

Assume moreover that `Z.hom` is separated and that every finite set of
points of `Z` lies in an affine open (`HasFiniteAffineNeighborhoods Z.left`).

- `affineChartWeilRestrictionSelfHom_isIso`: this morphism is an
  isomorphism. The Library's `affineChartWeilRestrictionTestEquiv A A Z hZ T`
  states that `p ↦ (Over.pullback (Spec.algebraMap A A)).map p ≫ counit` is a
  bijection for every test scheme `T`, and `selfPullbackLift_comp_isIso`
  applies.
- `affineChartWeilRestrictionSelfIso A Z hZ`: the resulting isomorphism
  `affineChartWeilRestriction A A Z ≅ Z` in `Over (Spec A)`.
