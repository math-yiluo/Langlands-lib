# The swap move on the items invariant

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapCase`.

The move of `segmentRunInvariant_move` (module `SegmentRunSwapInstance`) along the transposition of two
adjacent items `x`, `x'` of different segments, `L ++ x :: x' :: R ↦ L ++ x' :: x :: R`.

## Declarations

- `segmentRunInvariant_swap`: the items invariant of `L ++ x :: x' :: R` at `t₀` implies that of
  `L ++ x' :: x :: R`. Inputs: the cocycle relation; irreducible, admissible, square-integrable
  blocks; `x.1 ≠ x'.1`; the pair-polynomial factorization of the item images; a normalized
  presentation `Q` of the exchange of the item images (`swapPerm`), regular at the item centres
  at `t₀` with surjective value; and a restricted presentation `Z` of
  `N(swapTau · arrY A, w₁ δ, ·)` regular at `t₀`. The holomorphy point of the refined exchange is
  supplied by `exists_holomorphic_refinedSwap` (module `SegmentRunSwapMove`).
