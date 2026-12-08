# The signature-matrix representation of a Harris summand

Let \(P\) be a Harris Hilbert representation with a central character on
the full real centre and a unitary action on the norm-one group. Let \(S\)
be a submodule of its compact-finite vectors that is stable under the compact
group and the complex Lie algebra and irreducible for these restricted
actions. The multiplier-one subgroup acts topologically irreducibly on the
Hilbert closure of \(S\). The real group chart transports this action to the
product of signature-matrix unitary groups at the real places, giving
`harrisPacketSummandMatrix`.

The compact-finite vectors identify with the original summand by the closure
and finite-vector comparison for the multiplier-one action. The matrix Lie
action is the original Lie action restricted along the unitary pair inclusion
and transported through that identification. The compact chart identifies the
matrix stabilizer with the actual compact factor. Composition with the closure
inclusion injects the matrix compact intertwiners into the compact factor
intertwiners for the ambient representation, giving admissibility. The
Harish-Chandra compatibility and real exponential derivatives pass through
the finite-vector identification and the real group chart.

`harrisPacketSummandMatrix_discreteSeries` pulls Haar measure back to the
open multiplier-one subgroup of the norm-one group and pushes it to the
signature-matrix unitary group. If the compact-finite matrix coefficients of
\(P\) are square-integrable for the given Haar measure on the norm-one group,
the matrix realization is unitary and its compact-finite matrix coefficients
are square-integrable for the transported Haar measure.
