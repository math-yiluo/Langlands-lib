# Evaluation of the two-block compact denominator

`segmentPairCutPhase` is the ratio of the two centered uniformizer scalars
raised to the number of entries in the cut. `segmentPairCentralPolynomial`
uses these phases in `discretePairCentralDenominator`, with the first
segment's cuspidal rank and the sum of the two segment half-lengths.
`segmentPairCentralPolynomial_simple` specializes the simple-root and
grade formula to this polynomial under the unit-modulus assumption on the
phases.

`discretePairCompactDenominator_eval` evaluates the determinant pullback of
the clearing function from `DiscretePairCompactNumerator` at two complex
block parameters. Writing \(z=s_0-s_1\) and \(q\) for the residue
cardinality, the result is the central polynomial evaluated at \(q^{-z}\)
times the open-cell uniformizer scalar of the second block raised to the
number of cuts.

Evaluation commutes with polynomial substitution. The universal support
polynomial specializes to the product over cuts in the fibre, and each
factor gives the open-cell scalar times one minus the cut scalar ratio.
The ratio formula from `DiscretePairGeometricScalarRatio` identifies the
latter factor with the corresponding central factor. The cut with \(i+1\)
entries uses the real shift \(t+t'-i\), where \(t\) and \(t'\) are the
segment half-lengths.
