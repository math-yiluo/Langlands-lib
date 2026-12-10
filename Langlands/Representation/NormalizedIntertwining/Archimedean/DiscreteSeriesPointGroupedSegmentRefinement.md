# Regrouping consecutive segments for induction in stages

Choose a nonempty interval of whole segments. Group those segments into one
coarse block and keep each of the other segments as its own coarse block.
Within each coarse block the fine refinement lists the fine blocks of its
segments consecutively. `DiscreteSeriesGroupedSegmentRefinementStatement`
identifies the resulting flattened shape and the flattened local reversal
with the original fine shape and within-segment reversal.
`groupedSegmentRefinement_inducingData` also identifies the blocks and fine
parameters when the outer parameter is zero.

The construction gives the grouping used to isolate consecutive segments in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques
de l'École Normale Supérieure 22 (1989), Lemma I.8(ii), printed pp. 634–638.
Each fine label consists of its group, its segment in that group, and its
position within the segment. Both flattenings enumerate the same triples
in lexicographic order, so each triple has equal position and block rank in
the two orders. The inducing data agree at each such label. The reversal
replaces the last coordinate of the triple by its reverse position.
