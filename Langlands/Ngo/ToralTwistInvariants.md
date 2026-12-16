# Functions on the twisted toral quotient

In §1.3.3, printed p. 11 of *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), Ngô states that the quotient in the
sense of invariants persists under twisting. Here the assertion is made
after each further change of base. In the field case this is motivated by
flat scalar extension from the field for the split construction and
étale local triviality of the twist.

Let `W : A.Weyl` over `S` and `g : T ⟶ S`. The ring `W.invariants g` is
the subring of functions on the Cartan after base change to `T` whose
pullbacks by the action and second projection agree. Both maps come
from the product over `S` by base change. This tests invariance under
the whole group scheme. The comparison `W.quotientMap g` is pullback
from the toral quotient, with codomain restricted to this subring.
`ToralTwistInvariantsStatement` asserts that this ring map is bijective
under the field and root hypotheses of `ToralTwistCoverStatement`.
Taking `g` to range over the open immersions also expresses the
comparison on the sheaves of functions over `S`.

The module proves that the map lands in the indicated subring by
pulling back `W.invariant` and evaluating on global sections. For
`b : U ⟶ T`, `changeBase_naturality` checks the comparison between the
two pullbacks on their projections. Applying this identity to the
action and projection defines `W.restrict g b` on invariants. Applying
it to the quotient map gives `W.quotientMap_naturality`.
