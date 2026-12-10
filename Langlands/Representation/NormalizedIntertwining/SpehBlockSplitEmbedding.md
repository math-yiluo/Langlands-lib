# Embedding a Speh block into the product of two shorter ones

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3,
printed p. 623, use the inclusion `J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)`. This module
proves it in the segment picture, where a Speh block is the image of the longest normalized
operator on a segment of copies of `δ`.

## Lengths and factorizations

- `permutationInversionCount_revPerm_mul_add`: the inversions of `w₀ y`, with `w₀` the
  order-reversing permutation, are the pairs that `y` keeps in order, so the inversion counts
  of `w₀ y` and of `y` add up to the number of pairs `i < j`.
- `permutationInversionCount_revPerm_split`: hence writing `w₀ = τ (τ⁻¹ w₀)` is
  length-additive.
- `exists_injective_factor_of_comp_eq`: if `e ∘ d = E ∘ M` with `d` onto and `e`, `E`
  injective, then `M` factors through `d` by an injective intertwining map.
- `exists_injective_of_isNormalizedValue_comp`: suppose the cleared cocycle relation holds for
  `σ` and `σ'`, and the value at `σs` of a normalized presentation of `σ'` is an injection `E`
  after a map `D` out of `I(σπ, σs)`. Then every representation isomorphic to the image of a
  normalized value of `σ'σ` at `s` embeds into the target of `D`. The proof factors the value
  through its image (`exists_imageFactorization`), writes it as the composite of the two
  values (`IsNormalizedValue.eq_comp_of_cocycleAt`), and applies the previous lemma.
- `exists_segmentReversal_value_factorization`: at a point `u` where the simultaneous
  normalized reversal of the segments is regular, with the separate reversals regular at the
  offsets `a`, its value is an injection after a map into `I(J, t)`, the blocks `J_i` being
  isomorphic to the images of the separate reversals. It specializes
  `exists_segmentReversal_factorization` to one point.

## The two segments

For `k = k₁ + k₂ + 1` and the two segments of lengths `k₁ + 1` and `k₂ + 1` of the segment
shape `segmentShape`:

- `spehSplitOffsets` are the offsets `k_i/2 - j` inside the two segments;
- `spehSplitShift k₁ k₂ = (-(k₂ + 1)/2, (k₁ + 1)/2)` are the shifts of the two pieces;
- `spehSplitPerm k₁ k₂ = w_s⁻¹ w₀`, where `w_s = segmentReversal` reverses each segment:
  reverse all blocks, then each segment back.

`permutedParameter_spehSplit` shows that `spehSplitPerm` carries the centered exponents
`k/2 - j` to the segment offsets plus the shifts. `re_sub_pos_of_mem_permutationInversions`
shows that a parameter `c - j` decreasing along the blocks is strictly dominant for every
permutation, and `segmentReversal_strict_spehSplit` that the segment offsets plus the shifts
are strictly dominant for `w_s`.

## The embedding

`exists_spehSegment_embedding`: let `V` be isomorphic to the image of a normalized value `A`
of `w_s · spehSplitPerm = w₀` at `k/2 - j` on the segment of `k + 1` copies of `δ`, an
irreducible unitarizable square-integrable representation of `GL_{n₀+1}(F)`. Then there are
Speh blocks `J₁` for `(δ, k₁)` and `J₂` for `(δ, k₂)`, and an injective intertwining map
`V → I((J₁, J₂), (-(k₂ + 1)/2, (k₁ + 1)/2))`.

Proof. The blocks `δ` are irreducible, admissible and tempered. By `temperedStrictHolomorphy`
there are normalized presentations of `spehSplitPerm` regular at the centered exponents and
of `w_s` regular at their image, both points being strictly dominant for the respective
permutations. Since `w₀ = w_s · spehSplitPerm` is length-additive, the cleared cocycle
relation holds (`cocycleAt_of_length_additive`). The separate reversals of the two segments
are holomorphic at the offsets, and the images `J_i` of their values are Speh blocks for
`(δ, k_i)` by the definition `IsSpehBlock`. The value of `w_s` at the image point factors as
an injection after a map into `I(J, shifts)` (`exists_segmentReversal_value_factorization`),
and `exists_injective_of_isNormalizedValue_comp` gives the embedding of `V`.
