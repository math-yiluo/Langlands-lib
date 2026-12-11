# Finite-index induction of nondegenerate limits

`HilbertRepresentation.conjNormal` precomposes a Hilbert action with the
conjugation automorphism of its normal subgroup. The carrier and inner product
are those of the original action.

`isNondegenerateLimit_of_inducedEmbedding` applies the finite-index orthogonal
decomposition to an irreducible constituent embedded in the induction. Each
closed summand is isometrically equivalent to a conjugate of the inducing
action on the identity component. When each conjugate has nondegenerate limit
data, equivalence transports those data to the corresponding closed summand.
The orthogonal summands span the carrier and form the internal direct sum
required by `IsNondegenerateLimit`.

`exists_induced_ellipticCartanLimit` combines this decomposition with the
prescribed-numerator induction. The resulting representation has trivial
split action, is unitary on the norm-one group in its given Hilbert norm,
and has the specified nonzero coefficient in its Cartan numerator.
