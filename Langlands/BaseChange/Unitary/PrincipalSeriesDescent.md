# Left descents in the unitary matrix model

`IsElementaryEntry` lists the four forms of an entry used to select a
rank-one left factor. Choose a linear order on the components to select
one component from each conjugate pair. On a paired component use an
adjacent pair of positions. On a fixed component use adjacent positions
strictly before the center, the central pair in even dimension, or the
pair on either side of the central position in odd dimension. All these
entries are strictly upper triangular and neither endpoint is fixed by
the involution on positions.

The classification follows directly from order on a finite chain.
A nonidentity permutation must have an adjacent descent, since a strictly
increasing permutation of the chain is the identity. Mirroring preserves
a descent, reversing the ordering of both the indices and their images.
This puts a descent on the selected paired component or on the first half
of a fixed component. If one endpoint is the fixed central position, the
mirror gives a second descent. Transitivity then gives a descent across
the center, as required for the nonmultipliable root.

`MatrixChart.exists_left_descent` applies this argument to the inverse
permutation of a nonidentity Weyl class, using faithfulness from
`PrincipalSeriesPermutationRepresentatives`. The coordinate block function
is monotone because blocks are consecutive. If permutations preserve
blocks, the original and reversed inequalities on the endpoints therefore
force equal block indices. This gives a positive root entry in the sense
of `PrincipalSeriesEntryDegrees` also for a standard Levi.
