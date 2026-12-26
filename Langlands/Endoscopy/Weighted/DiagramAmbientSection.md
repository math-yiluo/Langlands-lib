# Ambient and dual sections on the common directions

This is the ambient part of the sign calculation for the normalizer
words in Mœglin–Waldspurger I.6.3(13). Assume the twist preserves the
base. An absolute orientation and an action on indivisible restrictions
are given, together with a homomorphism from the common acting group
to the absolute one.

`positive_of_chamber` shows that a common chamber cocharacter suffices
for agreement of signs, since taking a double preserves strict positivity.
`ambientProjection` uses this agreement and compatibility of the action
on the fixed lattice. The uniqueness of the indivisible restriction
proves equivariance in both cases of the projection. `multiple_move`
transports an actual lift of the double in each direction.

For a given absolute section and an equivariant map of its normalizer
carrying the words to the specified words, `geometric_labels` and
`dual_labels` establish the fibre condition for `outerSign`. The
calculation assumes an additive evaluation of the respective lattice,
agreement of the single orbit sum with the common coordinate at $-1$,
and agreement of the row's multipliability flag with occurrence of a
double. `OrientedSection` lets the product run over the entire fibre.
`DiagramPrimitiveLabels` then raises the single orbit value to the
ambient exponent. The geometric formula uses the coroot lattice and
the dual formula uses the root lattice.
