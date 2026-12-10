# Irreducible image of the reversal of a segment pair

`discreteSeriesPairImage` treats a pair of discrete series segments over ℝ or
ℂ. Assume `DiscreteSeriesEndpointPairIrreducibilityFor` for the field and
parameter system. If the two endpoint pairs fail `SegmentEndpointsSeparated`,
the normalized operator from the decreasing fine order to the within-segment
reversed order has irreducible image. The source order is specified by a
permutation giving weakly decreasing real parts. This applies to either
orientation of the pair.

The comparison is derived from the use of unlinked pairs in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.7 and the
segment reordering in Lemma I.8(ii), printed pp. 634–635. The Lean proof
first takes regular values for the shuffle that restores the given order and
for the two within-segment reversals. The shuffle starts from decreasing real
parts. The reversal only inverts pairs within a segment, where the exponents
are also decreasing. The centered segment quotients realize the reversal
range by the induction of their twists by the given centers.

The normalized cocycle identifies the full value with the composition.
`normalizedValue_range_eq_of_reversalShuffle` uses nonvanishing of the full
value and irreducibility of the induced realization to give equality of
ranges. The injective realization of this range then yields
`HasIrreducibleImage` for the full value.
