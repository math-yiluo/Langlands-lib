# The inversions of a merge

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMergeGaps`.

Moving one element `a` of a list past a block `M` that follows it inverts exactly the pairs
`(a, x)` with `x ∈ M` (`merge_inversion`). For a merge of a member into the item after it, this
identifies the inversions of the member permutation and gives its restricted presentation
along the segment parameters `t ∈ ℂ^m` (`exists_merge_YS`).

## Declarations

- `merge_inversion`, `merge_inversion_ofFn`: if `l'` is `l` with `a` moved past the block `M`
  following it, the index map of equal entries inverts only the pairs `(a, x)`, `x ∈ M`.
- `itemTgtList`, `tgtList`: the members of an item, and of an arrangement, in the order of the
  arrangement (increasing exponents inside items).
- `arrMember`, `ofFn_arrMember`, `segMember`, `ofFn_segMember`, `nodup_ofFn_segMember`,
  `segMember_spec`: the member at a position of the flattened arrangement.
- `segMember_move`: the member permutation `arrPerm A' * (arrPerm A)⁻¹` moves every member of
  `A` to its position in `A'`.
- `arrY_parameter`: the parameter at a position of the datum `arrY A (w₁ λ(t))` is that of the
  member of `A` there.
- `exists_merge_YS`: for a merge `A → A'` (the member `(i, lo)` moved past a block of later
  members of segment `i`), the member permutation on `arrY A (w₁ δ)` has a restricted
  presentation along the segment parameters `t ∈ ℂ^m`, regular at every `t₀`. Its inversions are the pairs
  `((i, lo), (i, j))` with `j > lo`, whose gaps `j − lo` are positive; then
  `exists_restricted_of_neg_one_lt` applies.
