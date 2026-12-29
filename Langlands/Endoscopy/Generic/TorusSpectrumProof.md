# Integral eigenvalues on the weight projections

`torusSpectrum` first treats a matrix \(A\) with a finite sum of
projections equal to the identity, on each of which left and right
multiplication by \(A\) act by the same scalar. A nonzero column of a
nonzero projection supplies an eigenvector. The scalar is a root of the
monic characteristic polynomial, hence is integral when the coefficients
are integral. Conversely, for a root take a nonzero vector in the kernel
of \(xI-A\). Some projection is nonzero on this vector, since their sum
acts as the identity. Applying this projection shows that the root is its
scalar. The polynomial splits over the algebraically closed field, so
integrality of the scalars implies integrality of all coefficients.

In split coordinates the tangent matrix is a sum of weight projections
multiplied by the corresponding character differentials. Scaling by \(c\)
multiplies these scalars by \(c\). The multiplication rule for weight
projections gives both multiplication identities used above.

As in `Weighted.ToralIntegralProof`, the character differentials add
because the dual number values all have constant term one. Pull the
additive subgroup of integral elements back along the scaled differential
on the exponent lattice. It contains every exponent with nonzero
projection if the characteristic coefficients are integral. The closed
immersion makes these weights generate the lattice, by
`CharacterRestrictionFiniteIndex.closure_weights_eq_top`. This proves the
claim for every character. The reverse implication uses only the values
on the weights.
