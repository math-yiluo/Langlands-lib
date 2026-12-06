# The coordinate exchange in signature \((1,1)\)

`harrisRankTwoExchange` proves `HarrisRankTwoExchangeStatement`. For rank two
with a single real place, an actual Harris real point of multiplier \(-1\)
has matrix \(\begin{pmatrix}0&1\\1&0\end{pmatrix}\). The theorem
`rankTwo_singlePlace_of_multiplier_neg` gives the converse constraint on the
signature data by applying positivity of the real multiplier in higher
rank or in the presence of a definite real factor.
[Real multiplier positivity](../Unitary/HarrisRealMultiplierPositive.md)

For a matrix tuple \(N\) with \(N\sigma(N)=c\), where \(c\) is an invertible
real scalar, `exists_point_of_mul_involution_eq_scalar` constructs its
inverse as \(\sigma(N)c^{-1}\). The right inverse is also a left inverse
in each matrix algebra. The real algebra chart pulls this unit back to the
given scalar-extended algebra. Compatibility of the chart with the
involution gives the similitude equation, so the unit and \(c\) define the
required real point.
[Real splitting](../Unitary/RealSplitting.md)

The coordinate exchange carries the signature matrix
\(\operatorname{diag}(1,-1)\) to its negative. Lifting the exchange therefore
gives the point of multiplier \(-1\). Multiplying by the exchange matrix
intertwines a diagonal matrix with the matrix whose two entries are
reversed. Injectivity of the real matrix coordinates lifts this identity to
ordinary conjugacy in `isConj_of_rankTwoDiagonalExchange`.
[Real matrix coordinates](HarrisKottwitzCentralizerLie.md)
