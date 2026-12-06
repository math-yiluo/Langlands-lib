# Models at finite places of connected components and their étale maps

Let `K` be a number field. For a scheme `X` over `K` (an object of
`Over (Spec K)`) whose underlying scheme is locally noetherian, and a connected
component `c` of it, `componentOver X c` is the open subscheme
`componentScheme X.left c` with the structure morphism
`componentι X.left c ≫ X.hom` to `Spec K`.

For a morphism `f : X ⟶ Y` over `K` between such schemes, `componentOverHom f c`
is the restriction `componentHom f.left c` of `f` to the component `c` of `X`
and the component `componentMap f.left c` of `Y` containing its image, viewed as
a morphism over `K`. It commutes with the structure morphisms because
`componentHom f.left c ≫ componentι = componentι ≫ f.left` and `f` lies over
`K`. `componentOverHom_etale` shows that it is étale whenever `f.left` is étale:
the restriction is `f.left.resLE` between open subschemes, and étale morphisms
are stable under this restriction. This lemma does not use that `K` is a number
field.

`exists_componentPlaceModels_with_etaleMaps` applies
`exists_placeModelFamily_with_etaleArrows` to all components at once. Its
hypotheses are:

- a finite index type `I` and schemes `X i` over `K` for `i : I`, each with
  locally noetherian underlying scheme and finitely many connected components;
- for every `i` and every component `c` of `X i`, the structure morphism of
  `componentOver (X i) c` is smooth and proper;
- an abelian scheme `A i c` over each `componentScheme (X i).left c`;
- a finite index type `α`, maps `src tgt : α → I` and morphisms
  `f a : X (src a) ⟶ X (tgt a)` over `K` whose underlying morphisms of schemes
  are étale.

The conclusion is a finite set `S` of finite places of `K` such that, at every
finite place `v ∉ S`, with `O_(v)` the localization of the integers of `K` at
`v` (`v.valuationSubringAtPrime K`), there are

- schemes `𝒳 i c` with morphisms `p i c : 𝒳 i c ⟶ Spec O_(v)` that are smooth
  and proper;
- morphisms `j i c : componentScheme (X i).left c ⟶ 𝒳 i c` making the square
  with the structure morphism of `componentOver (X i) c` and
  `placeGenericMap v : Spec K ⟶ Spec O_(v)` a pullback, so each component is
  the generic fibre of its model;
- abelian schemes `B i c` over `𝒳 i c` whose base change along `j i c` is
  isomorphic to `A i c`;
- for every `a` and every component `c` of `X (src a)`, a morphism
  `F a c : 𝒳 (src a) c ⟶ 𝒳 (tgt a) (componentMap (f a).left c)` that is étale
  and finite, lies over `Spec O_(v)` (`F a c ≫ p = p`), and restricts to the
  component map on generic fibres:
  `j (src a) c ≫ F a c = componentHom (f a).left c ≫ j (tgt a) _`.

The proof indexes the components by the sigma type `Σ i, ConnectedComponents (X i).left`
and the component maps by `Σ a, ConnectedComponents (X (src a)).left`; both are
finite. The family `componentOver (X i) c` consists of smooth proper schemes over
`K` with abelian schemes `A i c`, and the maps `componentOverHom (f a) c` are
étale by `componentOverHom_etale`. `exists_placeModelFamily_with_etaleArrows`
gives the set `S` and, for each `v ∉ S`, the localized models, abelian schemes and
finite étale arrows, which are then reindexed by `i, c` and `a, c`.
