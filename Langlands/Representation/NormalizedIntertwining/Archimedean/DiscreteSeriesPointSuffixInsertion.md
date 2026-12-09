# The exchanges in a segment suffix insertion

This module describes the permutations in the descending suffix induction of Mœglin–Waldspurger, §I.8(ii), printed pp. 636–638. The real parts in the fine source are weakly decreasing, and every entry of the previously extracted suffix has real exponent strictly below that of the new head.

`discreteSeriesSuffixInsertion` records the inversions of the three exchanges. First the new head moves to the end of the retained prefix, across entries with the same real exponent. Then it crosses precisely the entries of the previously extracted suffix. Finally the enlarged suffix crosses precisely the outside entries with real exponents in \([b,b+1)\), where \(b\) is the real exponent of the head. The suffix and head occupy a contiguous set of positions in both intermediate orders.

The proof compares the sorting keys for each pair of positions. The cut for \(b\) retains precisely the entries of real exponent at least \(b\), and the cut for \(b+1\) gives the upper boundary of the last set of exchanges.
