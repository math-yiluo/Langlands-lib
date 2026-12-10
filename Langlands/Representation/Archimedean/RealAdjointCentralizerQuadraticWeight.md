# The transverse square-root weight for the quadratic radial operator

For \(A_x=\operatorname{ad}x|_{\operatorname{im}\operatorname{ad}s}\), the weight `adjointTransverseWeight` is \(\delta(x)=|\det A_x|^{1/2}\). The transverse determinant is a smooth function of \(x\), so the weight is smooth wherever this determinant is nonzero. Taking logarithms along affine lines identifies \(d\delta_x\) with \(\delta(x)/2\) times the directional derivative of \(\log|\det A|\).

Suppose \(\operatorname{ad}s\) is semisimple and \(B\) is a symmetric nondegenerate invariant bilinear form on the ambient real Lie algebra. Write \(\square\) for the quadratic operator of \(B\) and \(\square_Z\) for the one of \(B|_Z\) on the centralizer \(Z\). At \(x\in Z\) with \(A_x\) invertible, `bilinFormLaplacian_adjointCentralizer_weighted` gives the following identity for an infinitesimally invariant \(C^2\) germ \(F\).
\[
\square_Z(\delta F|_Z)(x)
=\delta(x)(\square F)(x)+(\square_Z\delta)(x)F(x).
\]
The two mixed terms in the Hessian product rule both give half of \(\delta(x)\) times the radial first derivative. The proof uses the coordinate expansions in a basis and its dual to recover the drift from its pairings.

The identity is the product rule in the square-root normalization used in Wallach, *Real Reductive Groups I*, §§8.3.12 and 8.A.3. A vanishing centralizer Laplacian of the weight gives the corresponding intertwining identity.
