# Precomposition through the groupwise decreasing fine source

Let irreducible admissible discrete-series fine data be grouped into coarse
blocks over ℝ or ℂ. Start from any order of the full fine list whose
exponents have weakly decreasing real parts. Consider the two reversal
targets, one in the original groupwise order and one in the order obtained
by reindexing within the groups.

`DiscreteSeriesGroupedPrecompositionStatement` assumes regular normalized
values to the two targets and their comparisons from the groupwise
decreasing source as specified by `GroupedRangeComparison`. It also assumes
the consecutive reversal values and their local values. If the range
from the decreasing fine source to the first target equals that of the
first consecutive reversal, the corresponding ranges for the second
target are equal as well.

The proof uses the regular pre-shuffle of `discreteSeriesGroupedSorting`.
The permutation products identify the source of the internal operators
with the target of that pre-shuffle. After transporting the two values
and their kernel equality to this common source,
`discreteSeriesRangeTransfer` passes the range equality through the
pre-shuffle. This is a derived step for reordering segments in Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (1989), Lemma I.8(ii), printed
pp. 634–635.
