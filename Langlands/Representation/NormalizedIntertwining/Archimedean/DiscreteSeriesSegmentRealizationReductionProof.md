# Proof of the discrete series segment realization reduction

The theorem `discreteSeriesSegmentRealization_of_langlandsQuotientImage` proves
`DiscreteSeriesSegmentRealizationReduction`, which derives
`DiscreteSeriesSegmentRealizationStatement` from `LanglandsQuotientImageStatement`.
It differs from `discreteSeriesSegmentRealizationReduction` in the module
`DiscreteSeriesPointRealization`, whose hypothesis is `TemperedHolomorphyStatement`.

The reduction uses `segmentRealization_of_perm_offset` to realize a family
induced from individual reversal images at shifted base exponents. The quotient-image theorem
identifies each discrete series segment block with the reversal image at its
base exponents.

For segment `i`, set `off_i = x_i + k_i / 2`. The exponent at position `j` in
the segment is both `(k_i / 2 − j) + off_i` and `x_i + k_i − j`. The proof
passes this equality to
`exists_normalizedValue_isIsomorphicToRange_of_isSegmentQuotient`. The lemma
supplies a regular value with image isomorphic to `J_i`.

The realization from these images uses uniqueness up to permutation of the
block parameters. Over `ℝ`, the one-element parameter supplied by
`IsDiscreteSeriesBlock` has exponent with real part zero.
`realLanglandsParameter_perm_of_tempered` compares it with each of the two
parameters in the uniqueness goal. Over `ℂ`, the proof applies
`complexLanglandsParameter_perm` directly. The permutation laws for the pair
factors, together with the differentiability of the pair ε-factors, supply
the scalar normalization hypotheses.

With these inputs, the offset form of realization supplies holomorphy and
the injective maps `E(t)` along the parameter `segmentParameter k (t + off)`,
with the permutations in `DiscreteSeriesSegmentRealizationFor`. It supplies
one linear map on the compact charts and equality with the range of every
regular value. The choice of `off` makes this parameter the one in the
conclusion.
