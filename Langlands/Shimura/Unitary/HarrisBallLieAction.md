# The Lie action on weighted ball polynomials

Let the coefficient space be a complex inner-product space with a regular Levi action, and let the section weight agree with the Levi action evaluated on the trivialization. Write \(D_X\) for `ballPolynomialComplexDerivative` and \(\pi\) for `ballUnitaryAction` on the ambient \(L^2\) space. The norm isometry of \(\pi(g)\) gives preservation of the inner product.

For polynomial vectors \(v,w\), a norm-one element \(g\), and a real tangent \(Y\), differentiate the inner product with both arguments acted on by the tangent curve for \(Y\). In the first argument the conjugated curve acts on \(v\) before \(\pi(g)\). This gives
\[
 \langle\pi(g)D_{\operatorname{Ad}(g^{-1})Y}v,w\rangle
 +\langle\pi(g)v,D_Yw\rangle=0.
\]
At the identity this gives `ballPolynomialDerivative_inner_add`.

Along a curve through the identity with tangent \(X\), the inverse adjoint orbit of \(Y\) has matrix derivative \(-[X,Y]\). For fixed \(v\), the map sending the tangent matrices to \(D_Xv\) in \(L^2\) is continuous by finite-dimensionality of the matrix space. Splitting the difference quotient and using joint continuity of \(\pi\) gives the product rule for the action on the varying vector \(D_{\operatorname{Ad}(g^{-1})Y}v\). Differentiating the displayed identity and applying skewness for \(D_Y\) shows that \(D_XD_Yv-D_YD_Xv-D_{[X,Y]}v\) has zero inner product with every polynomial vector. This difference is itself a polynomial vector and hence is zero. Complex bilinearity extends the identity from real exponential tangents. The resulting Lie homomorphism is `ballPolynomialLieAction`.
