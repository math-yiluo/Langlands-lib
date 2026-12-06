# The Harris packet in the signature unitary group

`HarrisMatrixRealRepresentation` is a continuous, topologically
irreducible Hilbert realization on the signature unitary group with
admissible action of the matrix compact subgroup. It includes the
differentiated action on compact-finite vectors and its compatibility with
the stabilizer pair and the real-form exponential curves.

The norm-one and matrix realizations transfer by precomposition with the
inverse and forward group charts, respectively. The compact action
agrees in these coordinates, so the differentiated action transfers by
equality of the compact representations. The exponential curves in the
matrix model are the images of the curves used for the norm-one
derivative.

`IsHarrisMatrixPacketMember` tests unitarity, square-integrability of
compact-finite matrix coefficients, the action of the matrix centre, and
the common infinitesimal character on the compact-finite vectors.
`HarrisNormOneMatrixPacketComparisonStatement` identifies the types of
bounded equivalence classes for the norm-one and matrix packet tests.
The matrix tests use the pushforward of the given measure, the
restriction of the inverse of the given full central character
expressed on the matrix centre, and the restriction of the dual
coefficient Lie action. The comparison applies to any measure on the
slice and to the range \(3 \le n\) or an archimedean place distinct from
the distinguished one, as required by the chart.

The proof transports square-integrability under the chart and uses the
centre equivalence for the scalar action. Equality of compact
representations identifies the two actions of the enveloping algebra
centre. Precomposition with the chart preserves and reflects bounded
intertwiners, so it induces an injection on classes. For surjectivity,
precomposing a matrix realization with the chart and then with its
inverse restores the original matrix action.

This is the matrix realization of the signature unitary product of
Kottwitz, *On the \(\lambda\)-adic representations associated to some
simple Shimura varieties*, printed pp. 655 and 657 (PDF pp. 3 and 5).
Section 1 identifies the signature unitary product on p. 655 and defines
the packet on the full real similitude group by the contragredient
coefficient's central and infinitesimal characters on p. 657. Restriction
to the norm-one group and transport through the matrix chart give the
packet tests here, using the comparisons in
`HarrisKottwitzNormOneMatrixTests` and `HarrisKottwitzNormOnePacket`.
