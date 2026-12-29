# Whole column orbits over a symmetric coarse parabolic

These are combinatorial consequences of parabolic Bruhat decomposition for
the comparison of Jacquet filtrations in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, §4.3, pp. 84–86. The extra
coarse parabolic allows several fixed columns to be considered together.

Let $B$ describe the original columns and $M$ a symmetric coarsening.
`ColumnOrbits.Isolates` says that the coarse block opposite any coordinate
of a paired column contains only coordinates of its partner. Reflecting
twice shows that a coarse block meeting a paired column contains only that
column. For a whole cell described by an equivariant row assignment $x$,
`Isolates.fixed_label` shows that the assigned row is constant on each
coarse block. Indeed all fixed columns have to go to a row fixed by
reflection, and there is at most one such row.

`Isolates.fixed_orbit` concludes that this fine orbit is the full preimage
of the corresponding coarse orbit. Represent a point by an inverse
permutation matrix for the fine double coset. Equality of the coarse
double cosets gives permutations within rows and within coarse columns.
Constancy of the assigned row on each coarse block makes these permutations
invisible to the fine row assignment. The whole-cell criterion
`RowAssignment.coset_eq_iff` now gives equality of fine double cosets.

For a symmetric target shape, `Isolates.aligned_of_intersection` treats two
whole cells whose images meet after the pinned twist on the first one.
The twist reverses the coordinates on both sides of the representative.
The same double-coset argument shows that the row of every paired column
in the first cell reflects to the row of its partner in the second. This is
`ColumnOrbits.Aligned`. It imposes no condition on the individual placements
of fixed columns.
