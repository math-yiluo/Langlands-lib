# Determinant weights for a pair of character segments

`SegmentPairDeterminantWeightsStatement` computes the weights for the compact test reduction of the two-block intertwining integral. Let the block sizes be \(a=r+1\) and \(b=t+1\), and let \(x,y\) be their center parameters. The two inducing characters include the half-modulus exponents \(b/2\) and \(-a/2\). The additive determinant weight uses the parity or angular weight of \(p q^{-1}\) and the exponent \(x-y+\operatorname{exponent}(p)-\operatorname{exponent}(q)-(a+b)/2\).

On invertible matrices this weight cancels the quotient of the inducing characters after the change-of-variables power \(|\det A|_F^{a+b}\) is included. The proof uses the character formulas on field units and the addition law for complex powers of the positive determinant absolute value. When \(b\le a\), the \(b\) reciprocal Gamma factors have the arguments of `segmentPairRegularizer`. The proof reindexes the product from `Fin b` to a range and checks each argument.

The weight comes from the determinant integral in Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, formula (5.1). The boundary factors are those of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, p. 625.
