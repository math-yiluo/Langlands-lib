# Splitting the determinant on a dual Levi weight space

`LiftScalar.leviDeterminant` proves `LiftScalar.LeviDeterminantStatement`.
First `HasWeights.det` computes the determinant in the given basis. Upper
triangularity makes it a product of the diagonal entries. Reindexing by the
given bijection and applying the homomorphism law gives the torus value on
the sum of the weights. Multiplicativity of the determinant and invariance
under transport by the linear equivalence then split off the determinant
of the pinned action.
