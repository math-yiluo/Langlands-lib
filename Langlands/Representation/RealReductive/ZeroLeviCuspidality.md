# The compact Cartan criterion for a zero Levi

`ParabolicPair.ZeroLeviCuspidalityStatement` says that a compact Cartan
subalgebra in the norm-one group of an inner-type zero Levi implies that the
parabolic pair is cuspidal.

The norm-one subgroup of the zero Levi is the whole zero Levi. The resulting
Lie algebra equivalence identifies its Lie algebra with
`ParabolicPair.zeroLeviLieAlgebra` and preserves the ambient matrix of every
element. The proof transports nilpotence and self-normalization along this
equivalence. The defining condition for the compact Lie algebra depends only
on the ambient matrix, so it also holds for the transported Cartan subalgebra.

`ParabolicPair.isCuspidal_of_zeroLevi_discreteSeries` applies the forward
direction of `DiscreteSeriesExistenceStatement` to an irreducible discrete
series of the zero Levi. It takes the existence criterion as a hypothesis.
Its split component is trivial, so the proof supplies the trivial central
character to the criterion.

This is the compact Cartan implication used at the end of Langlands,
*On the Classification of Irreducible Representations of Real Algebraic
Groups* (1973), Lemma 4.10, UBC typeset p. 76.
