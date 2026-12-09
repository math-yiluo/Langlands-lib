# Permutations of centered segments

The segment shape is the flattening of the uniform refinement of the coarse
shape. `segmentBlockPermutation` applies the Library's refinement permutation
to that shape. On consecutive segment positions its value is the position of
the same factor in the reordered list of segments. The lexicographic order
formula for `finSigmaFinEquiv` yields `segmentBlockPermutation_strictMono`,
which supplies the order condition within each segment in the diagram.

`mem_segmentBlockPermutation_inversions_iff` uses the same lexicographic
order: two positions in one segment retain their order, and two positions
in different segments reverse exactly when their parent segments reverse.
`prod_segmentBlockPermutation_inversions` reindexes a product by an
inverted pair of parent segments and one position in each segment.

`exists_sort_segmentParameter` applies `Tuple.sort` to the real parts in the
order dual of the reals. In `permutedParameter`, acting by the inverse of this
permutation gives the nonincreasing order. This implies the strict lower bound
of `-1` for the real differences in the sorted list.

These are the permutation steps in the centered-segment specialization of
Mœglin–Waldspurger (1989), §I.8 and the proof of Proposition I.10.
[Le spectre résiduel de GL(n)](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
