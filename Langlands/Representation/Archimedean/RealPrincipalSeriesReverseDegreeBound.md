# Reverse degree estimate for a real principal-series embedding

`RealPrincipalSeriesReverseDegreeBoundStatement` assumes a quantitative compact Dirac estimate and the forward word bound for real scalar principal series. It considers a compact and Lie equivariant map from an admissible real Harish-Chandra module to a rank-matched scalar principal series. The module has a dense injective genuine smooth realization in a jointly continuous complex Banach representation.

There are constants \(C\geq 0\) and \(d\in\mathbb N\) independent of \(v\) and \(N\) such that
\[
\|Bv|_{O(n)}\|_\infty \le C(1+N)^d\,\|a(v)\|_E
\]
whenever \(Bv|_{O(n)}\) has matrix-entry degree at most \(N\). The norm on the right is the empty-word seminorm of the given realization.

For \(x\in O(n)\), the test function \(k\mapsto Bv(kx)\) obeys the sign condition for the inverse-character series by compact equivariance and pointwise inversion of the position characters. Its supremum norm is bounded by that of \(Bv\) and its Lipschitz constant has a uniform quadratic degree bound. The latter follows from `orthogonalPolynomialLipschitz` and the bounded matrix norms on \(O(n)\).

The proof tests the positive-diagonal translate of the fixed Dirac seed for the inverse-character series against this function. The evaluation equality of `realPrincipalSeriesBanachPairing` identifies the Haar integral with a fixed continuous Banach functional applied to the translate of \(a(v)\), times the Dirac scaling factor. More precisely the group argument of the original action is \(g_t^{-1}x\), because the Banach dual acts by inverse precomposition. The compact height bound, polynomial growth of that action and bounds on the seed's height and scaling factor bound the integral by a fixed power of \(t\) times \(\|a(v)\|_E\).

Using `exists_polynomial_scale`, choose \(t\) as a polynomial in \(1+N\) so that the Dirac error is at most half the desired profile norm. Taking the supremum over \(x\) and absorbing the half proves the estimate. The quantitative Dirac input comes from the compact approximation of Bernstein and Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Appendix A. The reverse comparison uses that input in the contragredient by means of the compact Haar transpose.
