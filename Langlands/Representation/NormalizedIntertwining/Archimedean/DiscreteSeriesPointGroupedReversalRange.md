# Reversal ranges after reindexing within groups

`DecreasingReversalRangeAt` says that regular values from any decreasing fine
source to a specified reversal target have the same range as regular values
of the consecutive reversal. Here decreasing refers to the real parts of
the fine parameters, and equality of ranges is equality of sets of
functions.

`DiscreteSeriesGroupedReversalRangeStatement` transfers this property to a
reindexing within the groups of a refinement over ℝ or ℂ. The fine inducing
blocks are irreducible admissible discrete series. The transfer uses the
grouped range and kernel comparison, and both sets of local reversals must
have nonnegative real differences at their inversions.

An inversion of the flattened original reversal lies in one group, so the
local inequalities give its regular value. The inversion hypothesis also
gives the inner values for use in `discreteSeriesGroupedPrecomposition`.
At a decreasing reindexed source the proof uses the inverse reindexing to
write the same source in the original coordinates and factors the target
permutation accordingly. This gives a derived range comparison for the
reordering in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989),
Lemma I.8(ii), printed pp. 634–635.
