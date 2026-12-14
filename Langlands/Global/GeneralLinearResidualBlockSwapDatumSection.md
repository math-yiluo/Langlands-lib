# Two-block cuspidal datum sections

The pair-section convention of `CuspidalPairEisenstein.IsSection` uses $T$ on the first block and the contragredient of $T'$ on the second. `blockSwapDatum` places these two actual cuspidal realizations in the family indexed by `blockSwapRanks r t`, whose entries are the block sizes minus one.

`isSection_iff_blockSwapDatum` identifies the sections in this convention with `IsCuspidalDatumSection` for the resulting family. The ordered sizes agree pointwise, so the two block shapes are equal. After transport, the block realizations agree at both indices, giving equality of the spaces `RealizedSections`. The unipotent condition follows by writing each matrix in the image of the unipotent radical. For the normalized slices the forward implication uses `isSection_mem_realizedSections`. In the reverse implication the product over two indices is the product of the values of the two indicated forms. Smoothness and compact finiteness are unchanged.

Applying `IsCuspidalDatumSection.isCuspidalAlong` gives `isCuspidalAlong_blockSwapSchemeSection`. In particular every pair section has vanishing constant terms along all strict standard refinements, independently of any continuation hypotheses.

Conversely, an arbitrary family of these two ranks is recovered by taking the second input to be the chosen dual of the second family member. Indeed, symmetry and uniqueness of contragredients give an equivalence of the double dual with the original realization. `cuspidalOperatorMultiplicityOne` gives equality of their underlying operator realizations, hence equality of the cuspidal realizations by proof irrelevance. `blockSwapDatum_dualRealization` then follows by evaluating at each index.
