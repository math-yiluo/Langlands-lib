# Diagonal parameters in the finite prescription

`ProductGlobalization.diagonalRep` supplies a representative of the local
parameter class specified by any finite list of continuous quasicharacters
of a completion. This construction extracts the matrix formula from
`FiniteCondition` in `ProductGlobalization`. It works for repeated characters
and has trivial Deligne action.

`artinHom` uses the inverse of the given Weil reciprocity coordinate,
following `artin`. The intended input is geometric reciprocity. Continuity
uses `CompletionPadic.completion_topology_eq` to compare the topology on
the completion with the canonical topology used in reciprocity.
Surjectivity follows from surjectivity of the projection onto the
abelianization and the reciprocity equivalence.

Compose the projection to the Weil factor, this abelian coordinate and
the list of quasicharacters with `GeneralLinear.Iwasawa.diagonalUnits`.
The diagonal matrix is semisimple by `BaseChange.isSemisimple_toLin'_diagonal`,
its dependence on the Weil argument is continuous by
`GeneralLinear.continuous_diagonalUnits`, and its entries on the Deligne
group are the constant entries of the identity. `diagonalRep_det` computes
the determinant as the product of the characters on the common argument.
`diagonalRep_perm` uses a permutation matrix as a simultaneous intertwiner.

Finally, any representative with the indicated matrix on every pair of
Weil and Deligne elements equals this one by extensionality.
`finiteCondition_iff` consequently replaces the existential choice of a
representative by a class equality for each row. It retains the determinant
identity on the base field, the count of ramified occurrences across all
rows and the unramified condition outside the given exceptional set.
