# General linear and multiplier coordinates of split similitudes

For chosen `SplitCoefficients`, `matrixEquiv` applies the two scalar
projections to every entry. Its inverse assembles pairs of matrix entries
using the inverse coefficient equivalence. Both maps are continuous for
the product topologies.

The form in each component is the permutation matrix of the reversal of
the index set. This matrix is its own inverse. The entry formula for
the adjoint conjugates the coefficient and exchanges the two indices
after reversing them. Thus in `matrixEquiv_adjoint` the adjoint exchanges
the two scalar matrices and takes each transpose across the antidiagonal.

The pair of matrices \((1,0)\) is a central idempotent and the adjoint
takes it to its complement. The first projection and the inclusion
\(A\mapsto (A,0)\) satisfy the hypotheses of `CentralExchangeSplitting`.
Its similitude equivalence yields `groupEquiv`, from the similitude group
to the product of general linear units and scalar units. The first
coordinate is the projection of the ambient matrix unit and the second
is the multiplier. Continuity of the inverse follows from the
central-idempotent formula for the value and inverse of the lifted unit,
using continuity of the adjoint, matrix operations, and scalar matrices.

The maps `splitGroupEquiv_baseChange` and `splitGroupEquiv_action` compare
the base and upper equivalences. The first applies the algebra map to the
matrix entries and the multiplier. The second applies the generator to
both. On matrix entries the proofs are the coefficient extension and
generator identities, respectively.
