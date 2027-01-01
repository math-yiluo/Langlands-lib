# A one-sided height modulo scalars

For an invertible matrix $X$ in positive dimension $d$ over an ultrametric
normed field, write $N(X)$ for the maximum of the norms of its entries and
$B(X)=\max(N(X),N(X^{-1}))$. Define

$$
 s(X)=d^{-1}\log|\det X|,\qquad H(X)=\log N(X)-s(X).
$$

These are `meanLogDet` and `projectiveHeight`. They supply a normalization for
the matrix cutoffs in the Lie algebra trace formula (Waldspurger 1995,
V.2–5). A central action by scalars must leave the cutoff unchanged. Keeping
$N(X)$ one-sided also allows a parabolic projector to determine its value on
a chamber. The construction is internal and uses the ultrametric determinant
and inverse estimates of `MatrixUnitDeterminantBound`.

`ProjectiveHeightStatement` asserts local constancy of both functions on
$\mathrm{GL}_d$. The function $s$ is additive on products and changes sign
under inversion, while $H$ is subadditive. For $Y=rX$ invertible,
$s(Y)=\log|r|+s(X)$ and $H(Y)=H(X)$. Both functions vanish if $B(X)\le 1$,
and $H$ is invariant under multiplication on either side by such matrices.

The entry norm is positive and the following estimates hold.

$$
 0\le H(X)\le 2\log B(X),\qquad
 H(X)+H(X^{-1})\le d H(X).
$$

In particular a bound on this one-sided height controls the inverse height.
The cutoff $H(X)\le t$ is exactly $N(X)\le\exp(t+s(X))$.
