# Normalized exchange of two character segment quotients

`DiscreteSeriesCharacterSegmentSwapStatement` gives regularity of the normalized
intertwiner exchanging two centered character segment quotients over ℝ or ℂ at
parameters with unseparated endpoints. It assumes an unnormalized presentation
whose denominator is `segmentPairRegularizer` evaluated on the difference of the
two parameters. This is the character case of the scalar cancellation in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.7, printed p. 625.

The proof obtains each quotient's Langlands parameter from its list of centered
determinant twists. The exchange has one inversion. The factor identity for that
inversion and the entirety and half-plane bound for the reciprocal singleton
factor give the inputs of `discreteSeriesSegmentPairHolomorphy`. The real and
complex epsilon factors are entire.
