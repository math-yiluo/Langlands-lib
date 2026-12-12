# A maximal shape with unitary block tests

`HasUnitQuotient` requires an irreducible genuine quotient of the normalized
Jacquet module satisfying `UnitBlocks` from `KPTemperedBlockCenter`. This is
the selection condition for the proof of the existence part of Zou, Lemma 3.19.

`oneBlock_irreducible` uses the one-block Jacquet isomorphism to identify the
module with a pullback along group equivalences. The entire module gives a
quotient. The lift of the uniformizer prefix of length one is central and
maps to a central element under those equivalences. A unitary central
character gives the desired scalar. Finally `exists_maximal` uses the finite
equivalence with subsets of simple roots to maximize the length among shapes
with such a quotient.
