# The start of the recursion: single members in order of decreasing exponents

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunStart`.

For the arrangement of single members listed with weakly decreasing real exponents, the items
invariant holds. The inner reversals are identities, so the item embedding is onto. The
normalized operator `N(y, w₁ δ)` putting the members in that order is bijective at `t₀`:
under hypothesis (a) its inversion gaps have real parts in `(−1, 0]`.

## Declarations

- `blockImageIncl_surjective`: the inclusion of the image of a surjective value is onto.
- `RationalFamily.value_affineRestrict`: the value of an affine restriction is the value of the
  full family at the image point.
- `reversalEmb_surjective`: if every inner value is onto, the reversal embedding is onto.
- `exists_segLine_bijective`: if the inversion gaps of `N(x, w₁ δ)` at `w₁ λ(t₀)` have real parts
  in `(−1, 1)`, it has a restricted presentation along `t ↦ w₁ λ(t)` (`t ∈ ℂ^m`) regular at `t₀`
  with bijective value
  (`normalizedHolomorphic_of_neg_one_lt`, `normalizedValue_bijective_of_abs_lt_one`).
- `single_value_bijective`: the value of the reversal of a single member is bijective.
- `tgtList_singles`, `segMember_arrPerm`: the order of the members in the arrangement of single
  members.
- `segmentRunInvariant_start`: the items invariant for the arrangement of single members listed with
  weakly decreasing real exponents. The presentation `X` comes from `exists_segLine_bijective`;
  its value is onto, and the arrangement embedding is onto by `reversalEmb_surjective` and
  `single_value_bijective`, so every element of the target is in the image.
