# Inversion minimization for ordered segment products

For a predicate `P` on segment lists, `HasLocalSegmentReductions P` records
two preservation rules. Unlinked neighbors may be transposed. For neighboring
segments with the first preceding the second, `P` holds either after the
transposition or after replacement by their union followed by any nonempty
intersection. `exists_segmentInversionMinimal` applies `Nat.find` to the counts
realized by lists satisfying `P`, using one such list to witness existence.
The count uses positions, so repeated segments retain their multiplicities.

Integral twist freeness makes the precedence relation acyclic.
`exists_adjacent_relation_of_inversions_pos` exposes an adjacent precedence
pair by swaps unrelated in either direction. Linkage implies precedence in
one direction, so the swaps preserve `P` and the inversion count. Transposing
the adjacent precedence pair decreases the count by asymmetry of precedence.
`Segment.IsUnionIntersectionReplacement.inversions_replace_lt` gives the
decrease for the replacement. Minimality therefore gives a count of zero.
This proves `HasLocalSegmentReductions.exists_ordered` and implements the
list argument of §6.7, printed p. 190. [Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
