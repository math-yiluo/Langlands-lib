# Permutation cancellation for the continued block sum

Let `C` be a datum Gram contour with coroot chart `hc`. For a source-to-target permutation $w$ in `C.weylSlots hc`, let $i(w)$ denote `C.indexOfSlot hc w`. The summand `slotTerm` is the product of the profile and translation weight `slotWeight` with the coefficient $g_{i(w)}(s)$. The coefficients can be arbitrary functions of the independent block parameters.

`blockSum_eq_sum_slotTerm` writes the complete `blockSum` as the sum of these terms over the permutation support. The proof expands the finite image of `weylSlot`, cancels the index lookup, and uses that the inverse permutation is the target ordering. Each index occurs exactly once.

`slotTerm_cancellation` gives sufficient conditions for `HasPermutationCancellation`. The equality pairs must have one orientation and equal ranks. Away from the zeros of the clearing product, the unweighted coefficients must change sign under each corresponding source transposition on its equality hyperplane. The product of the clearing factor and the **whole** `blockSum` must have a holomorphic extension on the given set. Closure under each transposition follows from `swap_mem_weylSlots`. The weight agrees by `slotWeight_swap`, so the sign passes to the weighted terms. The reindexing identity transfers the holomorphic extension to the permutation sum.

`slotTerm_aligned_cancellation` applies this criterion to `alignedPairs` of differences zero and one. On a chart satisfying `MatchesRanks`, the two source positions selected from equal-rank intervals have equal ranks, and `alignedPairs_oriented` transfers orientation from interval pairs. The coefficient sign and the holomorphic extension remain hypotheses in this specialization.
