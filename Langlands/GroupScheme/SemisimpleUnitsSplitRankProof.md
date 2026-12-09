# Split rank of the unit group of a semisimple algebra

`semisimpleUnitsSplitRank` proves `SemisimpleUnitsSplitRankStatement.{u, v}`.
The rank is the length of the left regular module. Both inequalities use
orthogonal idempotents in the algebra.

For the upper bound, a closed split torus acts through the inverse
right regular representation. `FiniteAlgebraTorusWeights` identifies the
weights with nonzero orthogonal idempotents and proves that the occurring
characters generate the character lattice. A finite generating set has at
least as many elements as the rank of the lattice. If \(e_i\) is a
weight idempotent, the left ideal \(A e_i\) is nonzero. The sum map from
the product of these left ideals into \(A\) is injective because right
multiplication by \(e_i\) recovers the \(i\)-th summand. Each ideal has
length at least one, so their number is bounded by the length of \(A\).
Taking the supremum over closed split tori gives the upper bound.

For the lower bound, semisimplicity expresses the left regular module as an
internal direct sum of simple left ideals. The family is finite because
the semisimple regular module is Noetherian. The number of summands is the
length of \(A\), by additivity of length and the fact that simple modules
have length one. Decomposing \(1\) gives a complete orthogonal family of
idempotents via `DirectSum.completeOrthogonalIdempotents_idempotent`. Right
multiplication by each idempotent acts as the identity on the corresponding
nonzero simple ideal. `FiniteAlgebraUnits.idempotentSplitTorusHom` scales
these ideals independently and gives a closed split torus of the required
dimension.

The proof uses finite dimensionality to replace the algebra with an
isomorphic copy in the universe of the base field. Tensoring that
isomorphism with each coefficient algebra gives natural isomorphisms on
units. `isoOfAffinePoints` identifies the affine group schemes, so they
have equal split ranks. The ring equivalence identifies the two left-ideal
lattices and hence preserves the lengths.
