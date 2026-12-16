# Scalar matching for the rational rank-two power

Let $K$ be a number field with a primitive root of unity of positive even order $n$. Use `KPTraceCoverData` for rank two and twist parameter zero. For $a\in K^\times$, `kpRankTwoScalarCoordinate` is the star coordinate of $aI$ obtained using the quadratic symbol on the negative determinant and trace, $(-a^2,2a)_v$. The trace is nonzero, so these coordinates make sense even though the matrix is singular in the sense of conjugacy classes.

`kpRankTwoScalarCoordinate_product` gives a restricted family with these coordinates mapping to the rational lift of $(aI)^n$. Indeed, the quadratic signs have finite multiplicative support and product one by `kpTraceQuadraticSign_product`. Their images in the roots of unity therefore satisfy the hypotheses of `kpTraceLocalPower_product`. At a finite place, `kpRankTwoScalarCoordinate_finite` identifies the coordinate in the twisted local model with `kpFiniteScalarLift`. It uses the finite comparison of quadratic symbols, transport of the coefficient inclusion and power lift, and base change of a scalar matrix.

`kpRankTwoScalarProduct` compares the product of values at these coordinates with the product at $aI$. The factors are the joint archimedean test and the finite tests at a set $V$ whose complement is tame. At infinity assume a joint spherical test and matching operators satisfying `MatchesCenter`. At each place of $V$ assume Schwartz–Bruhat tests satisfying the matching identity for all regular semisimple powers. The equality reads

$$
(T f_\infty)(z_\infty)\prod_{v\in V}\varphi_v(z_v)
 = f_\infty(aI)\prod_{v\in V} f_v(aI),
$$

where $z_v$ denotes the coordinate in the finite twisted model and $z_\infty$ is `jointStarScalar`.

The argument combines `jointTransfer_scalar` and `kpFiniteScalarTransfer`. Each $f_v(aI)$ equals $|n|_v\varphi_v(z_v)$. The product of these absolute values over $V$ is $n^{-[K:\mathbb Q]}$ by the product formula for the diagonal element $n$, since the omitted factors are one by tameness. This is also the multiplier from $f_\infty(aI)$ to $(T f_\infty)(z_\infty)$. The formula concerns the indicated test values and does not insert any measure or orbit multiplicities.
