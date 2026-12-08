# The real conjugation Jacobian with Cartan coordinates

The map \((g,a)\mapsto(g^{-1}\tau(a)g,\rho(g))\) records both the conjugated Cartan point and the coordinates \(\rho\) of the conjugator along the left Cartan action. Here the Cartan parameter has local increments \(\tau(a+\delta)=\exp(U\delta)\tau(a)\).

Write \(y=g^{-1}\tau(a)g\). Translating the first output back by \(y^{-1}\), differentiating the matrix product, and applying the inverse Cayley map give the Lie algebra differential
\[
(Z,\delta)\longmapsto(-DZ+T\delta,BZ),
\qquad D=\operatorname{Ad}(y^{-1})-1,\qquad
T=\operatorname{Ad}((gy)^{-1})U.
\]
The map \(B\) is the derivative of \(\rho\) in the Lie frame. The tangent at zero of the Cayley point map is twice the Euclidean-to-Lie coordinate map, and the inverse Cayley map gives the inverse factor.

`harrisAugmentedConjugationJacobian` assumes that \(y^{-1}\) is regular semisimple at every real place, that \(T\) parametrizes \(\ker D\), and that \(BT\) is the identity in the Lie frame. The two Cayley frames give a linear conjugation of the augmented differential. Two sign changes preserve its absolute determinant and reduce the calculation to `complementAugmentedDeterminant`. The transverse determinant then gives the product of the absolute placewise Weyl discriminants.
