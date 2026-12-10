# An unnormalized presentation for two segment quotients

Let \(\Delta_0,\Delta_1\) be segments of equal cuspidal rank whose centered
uniformizer scalars have absolute value one. Suppose the inducing blocks are
irreducible admissible quotients of the respective segment inductions.
`exists_discretePairUnnormalizedCentralPresentation` supplies a rational
presentation of the unnormalized transposition. Its denominator evaluates at
parameters \(s_0,s_1\) to \(a^k B(q^{-(s_0-s_1)})\), where \(k\) is the
minimum segment length, \(a\) is the open-cell uniformizer scalar at \(s_1\),
and \(B\) is `segmentPairCentralDenominator`.

The root factorization for \(B\) puts each root on a line
\(\operatorname{Re}(s_0-s_1)=j-(m_0+m_1-2)/2\) for \(0\le j<k\), where
\(m_i\) is the length of \(\Delta_i\). It also extracts a linear factor
whose cofactor is nonzero at the root. The root lines have nonpositive real
part, and \(a\) is nonzero. Thus the region where the integral has full domain
and its compact clearing scalar is nonzero contains a right half-plane in the
relative exponent.

On the intersection of the decay region and the nonvanishing locus, the
compact numerator theorem makes the cleared compact operator polynomial.
`exists_presentation_with_compact_denominator` continues this numerator,
preserving the chosen denominator. The evaluation formula for the compact
denominator then gives the displayed specialization. This combines the
open-cell Jacquet support calculation with rational continuation of the
unnormalized integral.
