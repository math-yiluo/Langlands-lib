# Orthogonal decomposition from a finite-dimensional commutant

`HilbertRepresentation.HasFiniteUnitaryOrthogonalDecomposition` expresses a finite
orthogonal sum of irreducible unitary representations with a specified bound on the
number of summands. The inclusions preserve the inner product and intertwine the
group action. Their sum is surjective, and the empty family is allowed for the zero
representation.

`HilbertRepresentation.exists_isOrthogonalSumOf_of_finiteDimensional_commutant`
gives this decomposition for a unitary Hilbert representation with finite-dimensional
commutant, with the dimension of the commutant as the bound.

For each vector, evaluation at that vector sends the commutant to a finite-dimensional
subspace containing its projection onto every closed invariant subspace. The
projection criterion `Langlands.Analysis.mem_discretePart_of_starProjection_mem`
therefore puts every vector in the discrete part. The orthogonal family from
`Langlands.Analysis.exists_orthogonal_irreducible_family` consequently spans a dense
subspace. Its projections in the commutant are linearly independent. Evaluating a
finite relation on a nonzero vector in one summand isolates the coefficient of that
summand. This gives finiteness and the dimension bound. The Hilbert sum isometry
for an orthogonal family has range equal to the closed span, so its finite sum is
surjective.
