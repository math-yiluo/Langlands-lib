# Common coordinates for untwisted convolutions

`exists_convolutionCoordinates` treats a family of standard expansions for a single test function. Suppose that each input has an associated automorphic twist $\omega_j$ and that the functions defined by `untwistedConvolution`
\[
 u_{j,\lambda}=\omega_j^{-1}\, I_\lambda(f)\phi_j
\]
span a finite-dimensional complex vector space. Then there are fixed twisted inducing forms $v_r$, points $x_s$, and a matrix $a$ such that
\[
 I_\lambda(f)\phi_j=\omega_j\sum_r b_{jr}(\lambda)v_r,
 \qquad b_{jr}(\lambda)=\sum_s u_{j,\lambda}(x_s)a_{rs}.
\]
The coefficients are meromorphic in coordinates with domain the whole parameter space, as needed by `SharedScattering.on_imaginary`.

The linear algebra in `exists_evaluationCoordinates` uses `Submodule.exists_fun_fin_finrank_span_eq` to select a basis from the generating set. `EisensteinJet.exists_evaluationEquiv` gives evaluation points identifying the span with coordinate space. The matrix is the change from these evaluation coordinates to the selected basis, computed on the standard unit vectors. This also handles a zero-dimensional span.

For convolutions, `StandardExpansion.convolution_sq` and inversion of automorphic twists show that each selected generator is a twisted inducing form. Expanding the samples by `StandardExpansion.hconv` expresses each coefficient as a finite sum of constant multiples of the original scalar coefficients. The meromorphic assertion follows from `StandardExpansion.hb`. Restoring the twist gives the displayed identity.
