# Weyl trace of a Harris algebraic coefficient

The split matrix realization transports an irreducible coefficient to an
irreducible algebraic representation of the general linear product with its
scalar factor. Choose a diagonal base with consecutive simple roots and a
highest weight \(\lambda\) for this representation. The statement retains
this highest-weight condition and the choice of base.

Write \(\delta_j=n-1-j\) in each block and set the scalar exponent of
\(\delta\) to zero. At a split diagonal point with entries \(d_{\tau,j}\)
and multiplier \(c\), the coordinate Weyl identity expresses the coefficient
trace times the descending Vandermonde product as the full signed Weyl
alternant for \(\lambda+\delta\). The scalar contributes
\(c^{\lambda_{\rm scalar}}\), and each block uses the real-place order of
the charts.

The proof checks that the rational point of the split torus maps to
`harrisSplitDiagonalRationalPoint` under the diagonal inclusion. It applies
`diagonalWeylCharacterTrace` and then uses the representation comparison to
identify the rational matrix trace with `harrisSplitDiagonalCoefficientTrace`.
Reindexing the block products and the permutation sum by the place
equivalence gives `harrisFullWeylAlternant`. For the shift itself its
alternant is `harrisWeylDenominator`.
