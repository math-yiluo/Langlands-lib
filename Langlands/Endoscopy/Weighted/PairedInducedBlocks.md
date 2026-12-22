# Measured blocks on paired Levi intervals

`PairedCut.Blocks` consists of an `InducedBlockFamily` on each of the two intervals of invariant Levi cuts, together with compatibility of the two individual block values in each family under passage to faces. The common frame on the second side is the pushforward of the first frame. The directions and frame needed on the second interval follow from `LeviDirections.paired` and `invariantFrame_realPush_iff`.

Write $\phi$ for `PairedCut.iso`. The ordinary coefficients satisfy
\[
d_1(L,U,W)=d_2(\phi L,\phi U,\phi W).
\]
Indeed `flat₂` identifies the ambient fixed flats. The order isomorphism preserves the bottom, so it also identifies each relative space, the intersection of the bottom flat with the orthogonal complement of the given flat. This gives the same Euclidean measure factor. The order conditions $U,W\le L$ agree on the two intervals, which proves `d_iso` even in the cases assigned zero outside the interval.

`Blocks.first_ordinary` applies `InducedBlockFamily.ordinary` directly. For `Blocks.second_ordinary`, apply the same theorem in the second family's interval and change both summation indices by $\phi$. The corresponding cuts have the same roots on the second side, so admissibility, the cut nodes and their face values agree. The coefficient identity gives precisely the ordinary splitting on the common interval.

`Blocks.bottom` is the value of the first family's removed block for the base Levi, at the top of that row's own interval. At the base Levi there is no proper elliptic child. Every child contains the base roots, whereas a proper step strictly decreases their number. `StableTower.stable_leaf` and evaluation of the removed block thus identify the bottom stable integral with `Blocks.bottom`.

Finally `Blocks.peels` uses both ordinary splittings, assuming stable comparison for the whole product and the removed block at every intermediate Levi and nonvanishing of this single ordinary bottom value. It yields `Peels` for the retained node values. The geometric comparisons and nonvanishing are hypotheses here.
