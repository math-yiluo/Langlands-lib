# Conjugation Jacobian along a Lie subgroup

`IsExpLieSubgroup H W` expresses that the image of \(W\) in the ambient
normed algebra is the exponential Lie algebra of the image of \(H\).
The subgroup contains the exponentials from \(W\), has short logarithms in
\(W\) near the identity, and preserves \(W\) under its adjoint action.

Let \(W\) be the Lie algebra of a subgroup, viewed as a subspace of the
ambient Lie algebra \(\mathfrak g\), and choose a projection onto \(W\).
In the resulting coordinates, \(X\) is transverse to \(W\) and \(Y\) belongs
to \(W\). The translation chart is \(\exp(Y)\exp(-X)\), and the conjugation
chart at \(u_0\) is \(\exp(X)u_0\exp(Y)\exp(-X)\).

`det_leftJacobian_conjugationChart_of_subgroup` shows that the left
Jacobian determinant of the conjugation chart is the left Jacobian
determinant of the translation chart multiplied by
\(\det(1-\operatorname{Ad}(u^{-1})\mid\mathfrak g/W)\), where
\(u=u_0\exp(Y)\). It assumes that \(1-\operatorname{Ad}(u^{-1})\)
preserves \(W\).

The proof uses the product and inversion rules for the left-trivialized
derivative. The left derivative of \(\exp(Y)\) lies in \(W\) by
`IsExpLieAlgebra.inv_mul_fderiv_mem`. The transverse contribution vanishes
on \(W\). After removing the common factor \(\operatorname{Ad}(\exp X)\),
the two derivatives have the same restriction to \(W\), and their quotient
maps differ by \(1-\operatorname{Ad}(u^{-1})\). The determinant identity
`det_relativeSliceMap` takes the determinants on the subspace and quotient.
