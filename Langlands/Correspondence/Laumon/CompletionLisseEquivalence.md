# Completion pullback of lisse sheaves is an equivalence

Fix a field `k` and a prime `ℓ`. The henselian end field `endField k`
sits inside `X = LaurentSeries k`, with the separable closures
`endGenericClosure k` and `SeparableClosure X`. The functor
`endCompletionLisseFunctor k ℓ` (module `CompletionLisse`) is pullback
of arithmetic `ℓ`-adic lisse sheaves along `Spec X → Spec (endField k)`.
This module proves that it is an equivalence of categories, and that it
restricts to an equivalence between the full subcategories
`SimpleFieldLisseSheaves ℓ (endField k)` and `SimpleFieldLisseSheaves ℓ X`
of simple lisse sheaves.

## Declarations

- `endCompletionMonodromyEquiv_naturality`: the stalk identification
  `endCompletionMonodromyEquiv` of a sheaf with its pullback is natural
  in morphisms of lisse sheaves. It is the naturality of the field base
  change comparison `fieldMonodromyBaseChange_naturality` for the
  inclusion of separable closures.
- `endCompletionLisseFunctor_faithful`: two morphisms with the same
  pullback have the same stalk map, by naturality and injectivity of the
  stalk identification; field monodromy at `endField k` is faithful on
  stalk maps (`ext_of_lisseStalkMap`).
- `endCompletionLisseFunctor_full`: a morphism `φ` of pullbacks gives,
  through the two stalk identifications, a linear map `t` of henselian
  stalks. It intertwines the henselian monodromies at every element of
  the form `completionRestriction k g`, by the intertwining property of
  `endCompletionMonodromyEquiv` and the naturality of monodromy for
  `φ` (`rep_naturality`). Since `completionRestriction k` is surjective
  (`henselianCompletionGalois`), `t` intertwines at every element of the
  Galois group of `endField k`. Fullness of henselian field monodromy
  (`fieldMonodromyFunctor_full`) gives a morphism `a` with stalk map `t`,
  and naturality with faithfulness on stalks at `X` gives
  `endCompletionLisseFunctor.map a = φ`.
- `endCompletionLisseFunctor_isEquivalence`, with
  `endCompletionLisseEquivalence`: the two results above and
  `endCompletionLisseFunctor_essSurj`.
- `endCompletionSimpleFunctor`, `endCompletionSimpleFunctor_isEquivalence`
  and `endCompletionSimpleEquivalence`: the lift to simple objects,
  using `simple_endCompletionLisseFunctor_obj_iff`. Morphisms of the full
  subcategories are those of the ambient categories, so full
  faithfulness is inherited; for essential surjectivity, the preimage of
  a simple sheaf on `X` is simple because its pullback is isomorphic to
  that sheaf.

## Source

Laumon (1987), `laumon-1987-fourier-weil`, (2.1.1)–(2.1.2.1),
pp. 151–152, sets up the separable generic fiber functor, and (2.4.1),
p. 162, sets the local transforms over henselian traits. The
equivalence proved here follows from the Library's field monodromy and
the comparison of the absolute Galois groups of the end and its
completion (module `CompletionGaloisProof`).
