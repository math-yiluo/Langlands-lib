# The quadratic radial formula on a real adjoint centralizer

Let \(B\) be a symmetric nondegenerate invariant bilinear form on the ambient finite-dimensional real Lie algebra. The skew adjointness of \(\operatorname{ad}s\) for \(B\) identifies the orthogonal complement of its range with its kernel. If \(\operatorname{ad}s\) is semisimple, the two subspaces are complementary, so the two restricted forms are nondegenerate. Their dual bases join to an ambient dual basis.

For such \(B\) and \(s\), take a point \(x\) of the real centralizer \(Z\) where \(A_x=\operatorname{ad}x|_{\operatorname{im}\operatorname{ad}s}\) is invertible. The theorem `exists_bilinFormLaplacian_adjointCentralizer` gives the radial operator on infinitesimally invariant \(C^2\) germs as the quadratic operator of \(B|_Z\) plus the derivative along a vector \(v\in Z\). It characterizes this vector by
\[
B(v,y)=\left.\frac{d}{dt}\right|_{t=0}\log|\det A_{x+ty}|
\qquad (y\in Z).
\]
The chain rule gives the centralizer part of the Hessian contraction. For the other part the transverse Hessian formula gives the derivative along a sum of brackets. The derivative vanishes on the transverse range since its directions are orbit directions at \(x\). The projection of the bracket sum onto \(Z\) thus gives the same derivative, and orthogonality leaves all the required pairings unchanged.

This gives the unnormalized quadratic step of centralizer descent in Wallach, *Real Reductive Groups I*, §§8.3.12 and 8.A.3, using the determinant derivative of `RealAdjointSliceQuadraticRadial`.
