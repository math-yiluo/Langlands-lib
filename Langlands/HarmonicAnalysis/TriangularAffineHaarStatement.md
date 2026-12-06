# Haar scaling for triangular affine coordinates

For finitely many second-countable topological additive groups \(X_i\)
with their Borel measurable structures, attach a
nonnegative integer height to each coordinate. Let \(D_i\) be
continuous additive automorphisms, and let \(f\) be a continuous
self-map of the product. Suppose \(f(x)_i-D_i(x_i)\) depends only on
the coordinates at heights strictly below that of \(i\).
`TriangularAffineHaarStatement` says that \(f\) is a homeomorphism.
If \(D_i\) pushes a sigma-finite translation-invariant measure
\(\mu_i\) to \(c_i\mu_i\), the pushforward of the product measure by
\(f\) scales it by \(\prod_i c_i\).

The measure formula combines the product of the coordinate scaling
identities with `FiniteTriangularTranslationStatement`. Solving the
coordinate equations in order of height gives the inverse. The
formulation accommodates several coordinates of the same height.
