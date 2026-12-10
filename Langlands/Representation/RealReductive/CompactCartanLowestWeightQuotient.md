# An irreducible lowest weight representation from the adjoint exterior power

`subrepresentationLieActionOfExpDerivative` restricts the complex Lie action
to a group-invariant subspace when the Lie action differentiates the group
coefficients along real exponentials. A functional vanishing on the subspace
has constant zero coefficient along the exponential curve of a vector in
that subspace. Its derivative is zero, so the real Lie action preserves the
subspace by separation with the dual annihilator. Complex linearity extends
this to the complexified Lie algebra.

`exists_irreducibleQuotientOfOrbitSpan_withMap` takes the span of the group orbit of a
nonzero vector \(f\) and quotients by a maximal proper invariant subspace.
Finite dimensionality gives such a subspace, and the invariant subspaces of
the quotient pull back to invariant subspaces containing it. Any invariant
subspace containing \(f\) contains the entire orbit span, so the image of
\(f\) is nonzero. Its Lie eigenvector equations descend to the quotient.
Extending a functional from the orbit span proves coefficient continuity
and the derivative formula on that span. Composing with the quotient map
then gives the same properties on the quotient. The theorem supplies that
surjective map and its Lie intertwining identity.
`exists_irreducibleQuotientOfOrbitSpan` uses the identity to retain the generating
vector's eigenvector equations in the quotient.

`exists_irreducibleLowestWeightRepresentation` applies this construction to
the nonzero wedge of the negative root spaces given by
`exists_lowestWeightVector_exteriorAdjoint`. The quotient has a nonzero vector
of weight \(-2\rho\) killed by each negative root space, where \(\rho\) is the
half sum for the chosen positive system of the compact Cartan.
