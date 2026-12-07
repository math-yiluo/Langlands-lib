# The square-integrable segment diagram on the refined segment list (MW §I.11)

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeTransport`
applies the square-integrable case of Lemma I.8 (`squareIntegrableSegment_chainRangeLe` in
`GenericSegmentRange`) to the refined segment list of `GenericSegmentRangeKeys`. This is the
step of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.11, p. 642, where
each `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,len_i}[v_{i,len_i}]` is replaced by its
square-integrable factors.

## The refined segment list as a segment list

The refined segments are the pairs `(i, l)`, numbered consecutively by `finSigmaFinEquiv`.
For the segment at position `q`, `refinedSegmentRank len n' q` is the index `n'_{i,l}`.
The segment has `k_i + 1` copies of a block of size `n'_{i,l} + 1`, with representation
`δ_{i,l}` (`refinedSegmentFamily`) and segment parameter `t_i + v_{i,l}`
(`refinedSegmentShift`). Its copy `c` has the key `(i, l, c)` (`refinedSegmentKey`).

- `refinedSegmentMove` plays the role of `w'` for the refined segment list. It sends a
  position in the flattened list of `π'` to the position in the refined segment list with
  the same key `(i, l, c)` by `refinedSegmentKey_refinedSegmentMove`.
- `refinedSegment_shape_heq` and `refinedSegment_blocks_heq` identify the shape and blocks
  of the refined segment list permuted by `refinedSegmentMove⁻¹` with those of the flattened
  list of `π'` (`flatSegment_size` gives the sizes).
- `refinedSegment_parameter_eq` and `refinedSegment_parameter_heq` identify the parameter
  permuted by `refinedSegmentMove⁻¹` with the parameter of the flattened list of `π'`.
  Its value at key `(i, l, c)` is `k_i/2 - c + t_i + v_{i,l}`.
- `refinedSegmentMove_heq` and `refinedSegmentReversal_heq`: `refinedSegmentMove` is
  `flatSegmentArrangement` (`y₁`; MW's `v w'`, printed p. 642), and the segment reversal of the
  refined segment list is `flatSegmentReversal` (MW's `μ`, printed p. 642).

Two general lemmas support these comparisons. `blockShape_eq_heq` says that block shapes with
the same length and the same sizes after the cast are equal and have the same rank.
`heq_blocks_of_heq_shape` says that block families on such shapes are heterogeneously equal
when their blocks are.

## The comparison

`flatSegment_chainRangeLe`: let `δ_{i,l}` be irreducible, unitarizable and square-integrable,
with `|v_{i,l}| < 1/2` and `ε ≤ 1 - 2|v_{i,l}|`. Suppose condition (a) of §I.11: for
`j₁ < j₂`, `-ε < Re(λ'(t)_{j₁} - λ'(t)_{j₂})`, where `λ'(t) = w'⁻¹ λ(t)`. Suppose also
condition (c): `-ε < Re(t_i - t_j)` for `i < j`. Then
`ChainRangeLe ψ ν Z z flatSegmentArrangement flatSegmentReversal` holds, where `Z` is the
flattened list of the `δ_{i,l}` for `π'` and `z` its refined parameter.

The proof transports the predicate with `chainRangeLe_transport` and the equalities above. It
then applies `squareIntegrableSegment_chainRangeLe` to the refined segment list. Its
hypothesis (a) is `refinedParameter_neg_one_lt`: entries of the refined parameter in
increasing positions have real difference greater than `-1`. For hypothesis (c), take two
refined segments `(i, l)` before `(i', l')`. If `i < i'`, then
`Re((t_i + v_{i,l}) - (t_{i'} + v_{i',l'})) > -ε - |v_{i,l}| - |v_{i',l'}| ≥ -1`. If `i = i'`,
the difference is `v_{i,l} - v_{i,l'} > -1`.
