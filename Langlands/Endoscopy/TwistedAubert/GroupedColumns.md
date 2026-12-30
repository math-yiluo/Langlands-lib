# Grouping the central columns

The symmetric coarse shape needed for the Jacquet comparison in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§4.3, pp. 84–86, can be recovered from the order of the original columns.
`RowRefinement` records the fine blocks in each row, with an equivalence to
the original column indices and equality of sizes. Its predicate `Ordered`
requires exact equality of the ambient coordinates. When the coarse cuts
are among the original ones, the refinement theorem in cut coordinates
supplies such a refinement and the original parabolic lies in the coarse
one.

`ColumnOrbits.grouped` assumes the paired columns are numbered from the
outside in and there is at least one fixed column. Keep the first and last
$r$ positions separate and send the interval between them to the middle
position of $2r+1$ positions. This map is monotone and surjective. Each
outer position has a unique preimage and each fixed column goes to the
middle. The involution on columns induces reversal on positions, so the
sums of the original block sizes over the fibers form a symmetric shape.

Use this map as a row assignment. The permutation sorting its coordinate
labels is the identity by monotonicity, so the new coordinate block is the
image of the original one. This gives both the cut inclusion and isolation
of the paired columns. The ordered refinement obtained from the cut
inclusion has the prescribed row map, as can be checked on one coordinate
of each positive block.
