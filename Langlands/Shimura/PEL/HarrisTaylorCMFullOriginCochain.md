# Alternating maps from origin evaluation on the Harris CM cover

`cmHarrisFullOriginFrame` evaluates a global form at the origin of a
translated ball chart on the norm-one Lie frame, extends in the complex
Lie arguments, and applies the inverse coefficient action of the chart
frame. The real-tuple formula is `cmHarrisFullOriginFrame_apply_incl`.

The rational and level translation law of the global form gives
`cmHarrisFullOriginFrame_translations`. Untwisting cancels the rational
coefficient action, so the scalar coordinates are left rationally
invariant and right level invariant. Their smoothness on real Lie tuples
follows from `isSmoothReal_cmHarrisFullUntwistedOrigin`. Multilinearity
and the real form of the norm-one Lie algebra extend smoothness to
complex Lie tuples.

`cmHarrisFullOriginAlternating` combines the scalar coordinates into the
tensor of fixed-level smooth functions with the complex coefficient
space. Its Lie arguments are precomposed with
`actualUnitaryPairProjection`. The two evaluation formulas identify the
result with the untwisted frame value and with the complex extension of
origin evaluation after applying the frame action.
