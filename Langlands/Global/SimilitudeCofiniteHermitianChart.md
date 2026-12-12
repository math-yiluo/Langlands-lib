# Completed Hermitian charts at almost all finite places

The second-kind condition gives an integral central element moved by the
involution. Its difference from its conjugate has integral inverse away from
finitely many places.

`CompletedHermitianOrderChart` records the matrix coordinates above a rational
finite place, equality of the completed order with the full matrix order in
those coordinates, and an integral Hermitian form realizing the involution.
`CompletedHermitianOrderChart.residueForm` extends this form to the coefficient
tensor over the rational residue field.

`eventually_completedHermitianOrderChart` proves existence for a second-kind
involution on a finite-dimensional simple rational algebra and a full order,
with the matrix size specified by the dimension over the centre. This is a
consequence of `eventually_completedMatrixOrder_eq` and
`exists_completedHermitianGram`. To check the unit hypothesis, an integral
basis detects nontriviality of the centre automorphism. The product description
`IntegralTensor.tensorEquiv` transfers the local integrality of the inverse
difference to invertibility in the coefficient tensor. To check stability,
`eventually_mem_localCompletedOrder_iff_basis` identifies the completions of
the given order and a stable integral order outside a finite set. The stable
order is supplied by `integralOrder_isStableOrder`.
