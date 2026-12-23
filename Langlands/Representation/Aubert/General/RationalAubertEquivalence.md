# The connected Aubert action as an autoequivalence

Fix a connected reductive group over a nonarchimedean local field and
choose the torus, generic cocharacter and order on simple roots used in
`rationalAubertAction`. Under `RationalAubertExactStatement`,
`rationalAubertAction_isEquivalence` proves that this action on the full
finite-length category is fully faithful and essentially surjective.
`rationalAubertEquivalence` packages the action as an autoequivalence.

This is a consequence of the functor properties in the formulation of
AGIKMS, Appendix B, Theorem B.2.3(1), together with the adjunction
`rationalAubertDualAdjunction`. It provides a way to compare maps by
applying the connected Aubert action, as needed in the induction
comparison of part (5).

Write \(D\) for the action and \(V\) for the smooth contragredient.
By the exactness hypothesis, \(D\) is faithful. Exactness and preservation
of irreducibles give preservation of length by `rationalAubertFunctor_length`.
Finite-length admissibility and compact open cofinality give the same
length calculation for \(V\) by `repLength_contragredient`, and smooth
biduality makes \(V\) an anti-equivalence. Thus \(H(X)=V(D(X))\) is faithful
and preserves length. Its right self-adjunction gives an anti-equivalence
by `finiteLengthAntiEquivalence`. Viewed as a functor to the opposite
category, this is the composite of \(D\) and the equivalence \(V\) in
that direction. Cancelling the latter proves the assertion for \(D\).
This argument does not identify the inverse functor with \(D\).
