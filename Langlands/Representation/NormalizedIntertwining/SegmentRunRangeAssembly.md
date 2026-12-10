# Assembly of the argument over arrangements of segment runs

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunRangeAssembly`.

From the single members in order of decreasing exponents to the full segments: the start
invariant (module `SegmentRunStart`), the moves of `exists_reachable` (module `SegmentRunCombinatorics`;
merges proved in `SegmentRunMoves`, exchanges taken as a hypothesis), and the comparison of ranges at
the full segments (module `SegmentRunEnd`).

## Declarations

- `hypP_finRange`: condition (P) of MW §I.8 for the full segments in their natural order, from
  the real parts of the centres: if `−1 < (top i − k i/2) − (top j − k j/2)` for `i < j`, the full
  segments are not linked or the earlier one dominates.
- `flatten_itemSrcList_singles`, `isArrangement_singles`: any duplicate-free list of all members,
  each as a single item, is an arrangement.
- `segmentRunInvariant_endArr_of_eq`: transport of the items invariant to `endArr` along equal lists.
- `segmentRange_of_swapMoves`: the range equality of step 2 at `t₀`. Hypotheses: the cocycle
  relation, tempered holomorphy, irreducible admissible unitarizable square-integrable blocks,
  presentations `Qi x` of the item reversals regular at the source offsets, (a) and (c) at `t₀`,
  segment data `D` with `D.k = k` and `D.top i = k i/2 + Re t₀ i`, and the exchange moves: for
  every arrangement `L ++ x :: y :: R` with `x`, `y` unlinked items of different segments, the
  items invariant passes to `L ++ y :: x :: R`. Proof: list the members by weakly decreasing
  real exponent (`segmentRunInvariant_start`); (c) gives condition (P) (`hypP_finRange`), so
  `exists_reachable` reaches `endArr` by merges and unlinked exchanges; the invariant is carried
  along (`segmentRunInvariant_of_reachable`, with `segmentRunInvariant_merge` for merges); and
  `endRange_eq` concludes.
- `itemSourceOffsets_sub`: differences of source offsets.
- `exists_itemPresentations`: normalized presentations of the reversals of all items, regular at
  their source offsets. The inversion gaps of a reversal at decreasing offsets are positive, and
  `normalizedHolomorphic_of_neg_one_lt` applies.
