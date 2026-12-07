# Keys for the refined segment lists of MW §I.11

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeKeys` is pure
combinatorics on positions. It serves the comparison of the images of `A₂ = N(w, w'π', ·)` and
`A₃ = N(ww', π', ·)` in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(Ann. Sci. ÉNS 22, 1989), §I.11, p. 642. There each `π_i` of the segment list of
`GenericSegmentDiagramStatement` is replaced by the factors `δ_{i,1}, …, δ_{i,q_i}` of a
presentation `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,q_i}[v_{i,q_i}]`. MW define the rearrangement
`v` by a formula and the permutations `μ` and `τ` in words (printed p. 642); the keys and the
lexicographic comparisons below are a formalization of that bookkeeping.

## Keys

- `SegmentKey k len` is the type of triples `(i, l, c)`: segment `i`, inner factor
  `l < len i`, copy `c ≤ k i`.
- `refinedSegmentLength k len` returns the largest copy index `k i` of the refined segment
  `(i, l)`, numbered consecutively by `finSigmaFinEquiv`. This segment contains `k i + 1`
  copies, indexed from `0` to `k i` as in `segmentPosition`. `refinedSegmentKey k len` names
  the positions of the refined list, where the copies of each segment are consecutive.
- `literalRefinementShape n len n' hsum i` is the block shape of rank `n i + 1` with sizes
  `n' i l + 1`. `segmentShapePosition n k` is `segmentPosition k` with values in the positions
  of `segmentShape n k`. `permutedSegmentRefinement` refines the block `j` of
  `π' = w'⁻¹ π` by the literal shape of the segment of `w' j`.
- `coarseSegmentKey` and `flatSegmentKey` name the refined blocks of `π'`, first as pairs
  (coarse block, inner position) and then as positions of the flattened list.
  `flatSegmentKey_apply` and `flatSegmentKey_flatten` give the key of the inner position `l`
  of the coarse block `j`: `(i, l, c)`, where `w' j` is copy `c` of segment `i`.

## Orders

`Lex3` is the lexicographic order on triples of natural numbers.
`finSigmaFinEquiv_symm_lt_iff`, `finSigmaFinEquiv_symm_eq_iff`,
`segmentShapePosition_symm_lt_iff`, `segmentShapePosition_symm_eq_iff` and
`segmentPosition_symm_lt_iff` say that consecutive numbering is lexicographic.
`refinedPermutation_flatten_lt_iff` describes the order after moving whole blocks by `σ`:
first by the target of the outer block, then by the inner position.
`flatSegment_refinedPermutation_lt_iff` applies this to the flattened list of `π'`.

With `κ = (i, l, c)` the key of a refined block:

- `flatSegment_move_lt_iff`: the move by `w'` (`refinedPermutation _ _ w'`; MW identify
  `w'` with an element of `S_q`, printed p. 641) orders the blocks by `(i, c, l)`.
- `flatSegment_reverseMove_lt_iff`: the move by `w w'`, with `w = segmentShapeReversal n k`,
  orders them by `(i, k_i - c, l)`. It uses `segmentShapePosition_symm_reversal`.
- `refinedSegmentKey_lt_iff`: the refined segment list is ordered by `(i, l, c)`.
  `refinedSegmentKey_segmentReversal`: `segmentReversal` of the refined segment list sends
  the key `(i, l, c)` to `(i, l, k_i - c)` (via `segmentPosition_symm_segmentReversal`).
- `flatSegment_length_eq`: the flattened list and the refined segment list have the same
  length (both are numbered by the keys).
- `flatSegmentArrangement` (written `y₁` below; in MW's notation of printed p. 642 it is
  the composite `v w'`) moves every block of the flattened list to its place
  in the refined segment list. By `flatSegmentArrangement_lt_iff` it orders the blocks by
  `(i, l, c)`.
- `flatSegmentReversal` is `segmentReversal` of the refined segment list, transported to the
  positions of the flattened list. It is MW's `μ` (printed p. 642), which preserves the blocks
  of `vD` and reverses the order in each of them. By `flatSegmentReversal_arrangement_lt_iff` the product
  `flatSegmentReversal * flatSegmentArrangement` orders the blocks by `(i, l, k_i - c)`.

## Inversions

Each of the following lemmas assumes that `κ` precedes `κ'` in a source order and follows it
in a target order. It concludes that both keys belong to the same segment `i` and that the
copy index of `κ` is smaller: `κ.1 = κ'.1 ∧ κ.2.2 < κ'.2.2`. The proofs unfold `Lex3`, derive
equality of the segments, and conclude with `omega` (using `Fin.val_rev`).

- `segmentKey_inversion_move_arrangement`: from `(i, c, l)` to `(i, l, c)`.
- `segmentKey_inversion_arrangement_reverseMove`: from `(i, l, c)` to `(i, k_i - c, l)`.
- `segmentKey_inversion_arrangement_reversal`: from `(i, l, c)` to `(i, l, k_i - c)`.
- `segmentKey_inversion_reversal_reverseMove`: from `(i, l, k_i - c)` to `(i, k_i - c, l)`.
- `segmentKey_inversion_move_reverseMove`: from `(i, c, l)` to `(i, k_i - c, l)`.

The lemmas `flatSegment_inversion_move_arrangement`,
`flatSegment_inversion_arrangement_reverseMove`, `flatSegment_inversion_arrangement_reversal`,
`flatSegment_inversion_reversal_reverseMove` and `flatSegment_inversion_move_reverseMove`
state the same for two positions `x, x'` of
the flattened list. Their hypotheses compare the positions under the corresponding pair of
permutations.
