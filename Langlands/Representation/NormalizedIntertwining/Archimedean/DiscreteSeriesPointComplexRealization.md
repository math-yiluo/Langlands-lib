# Realization of the complex discrete series segment reversal

`ComplexDiscreteSeriesSegmentRealizationStatement` gives an embedding of
the induction of the segment quotients into the reversal target. Its
compact chart map is fixed throughout the segment parameter space. The
reversal is regular at every parameter and each regular value has the
range of this embedding.

The Langlands quotient image property for complex discrete series
identifies each inner reversal with the corresponding segment quotient.
`discreteSeriesReversalImage` constructs the embedding for the full
segment reversal and computes the range of every regular ambient value.
All the inversion differences of the full reversal lie within individual
segments and have positive real part. The complex discrete series
closed-cone theorem therefore gives ambient regularity at every segment
parameter. Restricting along the affine parameter map preserves
regularity there, and `discreteSeriesRestrictedValue` identifies the
two values.

The transport out of segment order uses the equalities of inducing data
and parameters for two inverse permutations. This realizes the image
of the reversal arrow used in Mœglin–Waldspurger, Lemma I.8(ii), printed
p. 634. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
