# Reversal ranges in the strict strip of segment centers

For a nonempty segment list over ℝ or ℂ,
`DiscreteSeriesCenterStripRangeStatement` assumes irreducible admissible
discrete-series inducing blocks and the endpoint-pair irreducibility
criterion. If the real part of each earlier center minus each later center
is greater than \(-1\), the regular values to the reversal target have the
same range from a decreasing fine source and from the consecutive order.

The proof starts in dominance order, where the upper endpoints decrease.
It then removes adjacent descents of the segment sorting permutation.
Each exchange removes one inversion, and the inversions that remain
correspond to inversions of the preceding permutation. The center strip
ensures that every inversion of the starting permutation has unseparated
endpoints. The adjacent range transfer therefore applies at each exchange
and carries the equality back to the original order.

This implements the reordering of the segment list in Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (1989), Lemma I.8(ii),
printed pp. 634–635.
