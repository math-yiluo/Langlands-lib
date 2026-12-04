# Transition matrices in adic and condensed models

`adicCondensedFiniteFreeIso` identifies the image of a finite direct sum of
adic units with the finite free condensed module of the same rank.
`adicCondensedBasis` transports an adic trivialization using this isomorphism
and the comparison of the two pullbacks. No connectedness hypothesis on the
scheme is needed for either construction.

The compatibility with pulling back a basis is checked on the biproduct
injections, where it is compatibility with pullback of the unit.
`adicCondensedBasis_transition` then uses the composition and congruence
isomorphisms of pullback: for two maps `a b : P ⟶ W` with `a ≫ g = b ≫ g`,
the adic transition morphism `AdicSheaf.transitionHom`, transported by
`adicCondensedFiniteFreeIso`, is the change of basis between the pullbacks
of `adicCondensedBasis` along `a` and `b`.

`adicCondensedTransition_hom` specializes this to a fibre product
`IsPullback a b g g`: the transition `finiteFreeTransition` of the two
pullbacks of `adicCondensedBasis` is `adicCondensedFreeMap` of the adic
transition morphism, after identifying both pulled back free modules with
the finite free module on `P`. The proof applies the general formula
`finiteFreeTransition_hom_eq` and `adicCondensedBasis_transition` with the
same commutativity proof that the general formula produces; the transition
morphism does not depend on that proof. `adicCondensedFreeMap_entry`
extracts the endomorphism on each pair of summands by the corresponding
injection and projection.
