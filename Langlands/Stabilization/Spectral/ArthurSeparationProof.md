# Proof of the ordinary operator comparison

The theorem `arthurSeparation` proves `ArthurSeparationStatement`, the
ordinary separation of Mœglin–Waldspurger X.5.1 with the operator order of
Arthur's (3.1.1)–(3.1.2), by changing every selected proper term of
`ordinarySeparation` to the transported parabolic.

## Changing the base of one term

The realized ordinary transfer $T$ intertwines the right actions, since
the automorphism, twisting point and character are trivial. The standard
map $M_0$ intertwines them in the opposite direction. Thus $TM_0$
commutes with the integrated action on the transported parabolic by
`testOperator_intertwine`.

In `change_base`, apply `weightedTrace_independent_selected` with
$M_0^{-1}$ on the source and $T^{-1}$ on the target, interchanging the
roles of the two maps for the second presentation. The two commuting
squares reduce to inverse identities. Since $M_0^{-1}$ intertwines the
right actions, it identifies the two selected subspaces. Unitary
conjugation therefore preserves trace class and the trace of the
compression. Commuting the integrated action with $TM_0$ gives the
order of (3.1.1). `change_term` applies this argument to the realized
operators of `ProperFamily.terms`: the transfer identity
`isTwistedTransfer_of_realizes` becomes plain intertwining once the
adjoint action and the character are trivial.

## Assembling the separation

Assemble the proper inputs from the height theorem and the section,
transfer and standard operator results (`inducedRealization`,
`inducedTransfer`, `standardTerms`), and the slice inputs from the
corresponding comparison and estimate theorems. Remove the unit character
twists from the discrete counts. Compactness of the outside level follows
from the matching compact open level, and distinctness of the labels from
zero extension of the Hecke functions. `CountedDiscreteSpectrum.rows` then
gives the elliptic rows required by `ordinarySeparation`, whose remaining
hypotheses are supplied by `properSliceSeparation`, `fixedRadius`,
`ellipticSeparation` and `properFibre`.

Keep its absolute radius sum and apply `change_term` to every proper
compression. Finite sum congruence with unchanged orbit weights identifies
`arthurSum` with `orbitSum`. Substitution gives the asserted separation.
