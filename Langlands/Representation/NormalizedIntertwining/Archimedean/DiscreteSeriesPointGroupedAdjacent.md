# The fine permutation of an adjacent segment exchange

Group two adjacent segments into a common interval and put each other
segment in its own group. The adjacent transposition restricts to a
permutation of the segments in each group. Its restrictions are the
identity outside the two-segment group, whose two segment labels are the
starting position and its successor.

`DiscreteSeriesGroupedAdjacentStatement` identifies the fine permutation
of this adjacent transposition with the internal permutation obtained
by applying the local fine reindexings inside the groups. The proof uses
`intervalInnerPermutation_label` to identify the order map on segments
and `groupedSegmentReindexing` to identify its action on fine positions.
This is the adjacent specialization of the grouped reindexing comparison
for the reordering step in Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)* (1989), Lemma I.8(ii), printed pp. 634–635.
