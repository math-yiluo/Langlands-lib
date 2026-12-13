# Gram conjugators for ordinary adelic stable classes

`exists_adelicGramConjugator_of_stableClass` gives an adelic algebra
unit whose Gram commutes with the rational parameter and whose
conjugation recovers the given adelic similitude. It is an algebra
coordinate for the ordinary stable classes considered by Clozel,
*The fundamental lemma for stable base change*, Duke Math. J. 61
(1990), §6.2, pp. 285–286.

At each place, stable conjugacy gives equal multipliers and conjugacy
of the underlying algebra units. The multiplier equality holds
adelically by coordinate extensionality. Tensor extension to the
adeles of the CM centre commutes with projection at each place, so the
underlying units are locally conjugate there as well. The rational
unit lies in its field centralizer. The minimal polynomial in that
field annihilates it, and commutativity of the centralizer gives a
separable splitting-chart characteristic polynomial.
`isConj_adelic_of_local_isConj` gives the adelic unit conjugacy over the
centre. Transport back along `divisionTensorAdelesEquiv` and apply the
Gram construction at the common multiplier.
