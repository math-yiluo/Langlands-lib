# Real conjugation in Harris Cayley coordinates

For a placewise regular semisimple element \(t\), let \(D=\operatorname{Ad}(t)-1\) on the real unitary Lie algebra and let \(P\) project onto \(\ker D\) along \(\operatorname{im}D\). The source coordinates give \(Y=PZ\) and \(X=Z-Y\) for a Lie algebra vector \(Z\). In the Cayley chart right translated from \(qtq^{-1}\), the group map is
\[
q\exp(X)\exp(Y)t\exp(-X)t^{-1}q^{-1}.
\]

`harrisRealConjugationDifferential` differentiates the matrix product at \(Z=0\). The resulting Lie algebra vector is \(\operatorname{Ad}(q)(X+Y-\operatorname{Ad}(t)X)=\operatorname{Ad}(q)(P-D)Z\). The inverse Cayley transform at the identity contributes the Cayley coordinate frame at zero.

`harrisRealConjugationJacobian` multiplies the absolute coordinate determinant by the Haar density at zero. The reciprocal frame determinant in that density cancels the frame factor. The determinant of \(\operatorname{Ad}(q)\) is one, and `harrisWeylDeterminant` identifies the remaining determinant with the product of the matrix Weyl discriminants.
