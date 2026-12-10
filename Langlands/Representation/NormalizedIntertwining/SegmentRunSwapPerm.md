# The member permutation of a permutation of items

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapPerm`.

If the items of `A'` are those of `A` permuted by `σ`, the refined permutation of the flattened
arrangement `A` (outer blocks moved by `σ`, inner order kept) is, in segment positions,
`arrPerm A' * (arrPerm A)⁻¹`. The module also defines, for a fixed permutation `w₁` of the
segment datum, the permutation `arrY A` of the datum `w₁ (δ, λ)` that puts `A` in place.

## Declarations

- `flattenBlockEquiv_val_eq`: flattened indices of equal refined shapes agree.
- `arrPosition_flattenBlockEquiv`, `memberEquiv_eq_of_get`, `arrPerm_apply_arrPosition`: the
  segment positions of the flattened arrangement in terms of items.
- `refinedPermutation_arr_heq`: the refined permutation of the flattened arrangement is
  `arrPerm A' * (arrPerm A)⁻¹` in segment positions.
- `arrY`, `arrY_mul`, `arrY_spec`: `arrY A = arrPerm A * w₁⁻¹`, read on the positions of
  `w₁ (δ, λ)`; it satisfies the hypothesis `hzy` of `SegmentRunInvariant`.
- `arrY_move`: `(arrPerm A' * (arrPerm A)⁻¹) * arrY A = arrY A'`.
