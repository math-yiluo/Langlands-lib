# Local and global reindexing of grouped segments

Group a consecutive interval of whole segments and leave each other segment
in its own group. Reindexing the segments inside the groups induces an order
map on all the original segment labels.

`DiscreteSeriesGroupedReindexingStatement` identifies the corresponding fine
permutation with the permutation that acts by the fine reindexing of each
group. Both expressions send a given fine label to the same within-segment
position after reindexing its segment. The local and global enumerations
agree on position numbers since reindexing preserves the fine length of
each group. The identification is used in a derived induction-in-stages
approach to the reordering step in Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)* (1989), Lemma I.8(ii), printed pp. 634–635.
