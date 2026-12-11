# Reductivity from the split Cartan hypotheses

For a finite-dimensional complex Lie algebra, `IsSplitCartan.hasCentralRadical`
deduces reductivity from the split Cartan hypotheses in
`ParabolicIndependenceStatement`. The proof uses the simultaneous weight basis
constructed in `BorelIndependence`.

The coordinate formula `WeightBasis.repr_lie` says that bracketing by a Cartan
element scales each coordinate by its weight. Suppose an ideal contains an
element with a nonzero coordinate for a nonzero root. Among such elements,
choose one with the smallest support. For any other coordinate in its support,
choose a Cartan element that separates the two weights. Subtracting the scalar
for the other coordinate from the corresponding adjoint operator reduces the
support, so the chosen element is a multiple of the root vector.

If a solvable ideal contains a root vector, it contains the positive vector
of a normalized rank-one triple by the one-dimensionality of the root space.
Each term of the derived series containing this vector also contains its
bracket with the negative vector. Bracketing the resulting coroot with the
positive vector places twice the vector in the next term. Solvability forces
the vector to vanish. Consequently the radical lies in the zero-weight space.
Its brackets with the ambient algebra also lie in that space and vanish by the
diagonal coordinate formula. This proves that the radical is central.

The same coordinate formula proves `IsSplitCartan.isCartanSubalgebra`. An element
normalizing the Cartan brackets into the zero-weight space, so its brackets with
the Cartan vanish. It lies in the zero-weight space itself. The Cartan is
nilpotent because it is abelian.
