# The common decreasing fine order within coarse groups

`groupedDecreasingOrder` sorts the fine positions of each coarse group by
weakly decreasing real exponent. Its inverse permutes the given data into
that order. The discrete-series and irreducible admissible block hypotheses
are preserved by this permutation.

`DiscreteSeriesGroupedSortingStatement` gives regular normalized values over
ℝ and ℂ for every choice of permutations inside the sorted groups. It gives
both the value on the flattened induction and the values for the individual
groups. The first uses regularity for internal permutations, and the others
use the inversion half-plane result on each decreasing parameter.

From any decreasing order of the full fine list, the permutation into this
grouped source also has a regular normalized value. Its inversions have
nonnegative real exponent differences because the whole source is decreasing.
The grouped source supplies regular maps for an induction-in-stages
comparison of consecutive segment orders. This is a derived approach to the
reordering step in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(1989), Lemma I.8(ii), printed pp. 634–635. The nonnegative inversion bounds
use the regularity condition in §I.1(2), printed p. 607.
