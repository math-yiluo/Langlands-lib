# Reindexing whole segments

A permutation of segments induces a permutation of the concatenated fine
list. It takes each fine position to the same position in its segment after
reindexing. `segmentReindexPermutation` uses the segment labels and the
invariance of the total fine length to pass between the two ordered lists.
In the convention of `SpehBlockPermutations`, `segmentBlockPermutation n k τ⁻¹`
has the same action on fine positions for every rank function `n`.

`DiscreteSeriesSegmentReindexingStatement` identifies the reversal in the
new list with conjugation of the original reversal by this permutation.
Both sides send a fine label to its reversed position inside its segment.
The inducing-data comparison uses the same labels to match the fine sizes,
blocks, and exponents. These identifications apply to the segment reordering
in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), Lemma I.8(ii),
printed pp. 634–638.
