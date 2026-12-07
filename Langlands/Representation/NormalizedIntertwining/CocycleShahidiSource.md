# Two-block induction on Shahidi's balanced parameter line

The parameter \(z\) in Shahidi's normalized induction corresponds to the
pair of exponents \((z/2,-z/2)\). The continuous linear parameter map
`balancedTwoBlockParameterCLM` has difference \(z\) and thus supplies the
test line for `adjacentScalar_of_sliceScalar`.

`balancedShahidiSourceEquiv` uses the normalized induction equivalence of
the two inducing families. In each slot the representation equivalence is
the identity on the same determinant twist.

The swapped shape is Shahidi's target shape on the same ambient group.
`balancedShahidiTargetEquiv` transports the blocks and the exponents
through this shape equality, then applies the factorwise equivalences.
Both induced maps act on evaluations by the corresponding equivalence
of the inducing tensors. On pure tensors the source and target
equivalences identify the permutation of the normalized operators'
coefficients with Shahidi's flip.
