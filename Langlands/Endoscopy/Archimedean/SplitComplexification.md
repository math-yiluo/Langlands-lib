# Orthogonal transport on complex split parameters

MW IV.1.1, pp. 424–425 fixes invariant positive quadratic forms and extends them to Hermitian forms on the complexifications. The Weyl action in IV.1.4, p. 433 transports both the real split heights and the complex linear forms used to twist representations. `SplitComplexificationStatement` gives the linear algebra relating these operations in orthonormal coordinates.

`PW.RealCoordinates n` is Euclidean $\mathbb R^n$, embedded by `PW.realInclusion` into `PW.Parameter n`. For every real linear isometric equivalence $e$ there is a unique complex linear isometric equivalence $u$ extending $e$ in the sense of `PW.ExtendsReal`. It commutes with the projection `PW.realPart` and satisfies
$$
\sum_i (u z)_i(e x)_i=\sum_i z_i x_i
$$
for every complex parameter $z$ and real height $x$. The pairing has no conjugation. It identifies the extension with the dual action by the inverse map, since $e$ is onto. In particular simultaneous transport preserves the exponent in `Height.exponential`.

This is a coordinate consequence of extending an orthogonal map by complex linearity. It assumes that the real coordinate change is an isometry.
