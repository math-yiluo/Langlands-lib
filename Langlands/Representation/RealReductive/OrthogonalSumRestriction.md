# Finite orthogonal sums on a subgroup

Let a unitary representation of a group restrict to a finite orthogonal sum
of irreducible representations of a subgroup. Then the original representation
is a finite orthogonal sum of irreducibles. The restriction of each one is an
orthogonal sum of representations from the given family. No normality or
finite index is needed. The functions selecting terms from the subgroup
family in `exists_isOrthogonalSumOf_of_restrict` carry no injectivity claim.

This result is derived from Hilbert space arguments for use with the identity
component of a real reductive group. In particular, a decomposition on that
component can be used even when individual summands are moved by the full
group. The full summands can be chosen with spaces in the same universe as
the subgroup summands.

## Proof

For an isometric intertwiner $j$ of unitary representations,
`extendCommutant` sends $T$ to $jTj^*$. The adjoint also intertwines, and
compression recovers $T$. Thus the commutant on any subrepresentation of
a finite orthogonal sum is finite dimensional by `OrthogonalSumCommutant`.
Apply `UnitaryFiniteCommutantDecomposition` there. If an irreducible
representation embeds into the sum, the adjoint of that embedding is nonzero
on some summand by surjectivity of the sum map. The corresponding nonzero
bounded intertwiner gives an isometric equivalence by the unitary Schur
lemma. This replaces the pieces in the new decomposition by members of the
given family.

The commutant of the full group is contained in the commutant of the
restricted representation, so it too is finite dimensional. Decompose for
the full group and bound the length by the dimension of the latter commutant.
After reindexing by a finite ordinal, the subgroup sum map exhibits the
ambient space as a quotient of a small type. Every isometric subspace is
therefore small as well. Transport the full summands by linear isometries to
these smaller models. Finally apply the subrepresentation argument above
to each of their restrictions.
