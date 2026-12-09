# Polynomial growth of exponential factors on the opposite chart

Let \(Y\) be an opposite nilradical coordinate for a parabolic pair \(P\).
In the ambient algebra \(\mathcal A\), conjugating \(Y\) by inverse
powers of the opposite regular split element sends it to zero. The
lower coefficients of the characteristic polynomial of left
multiplication are continuous and invariant under conjugation. They
therefore agree at \(Y\) and at zero. Cayley–Hamilton gives \(Y^d=0\),
where \(d=\dim_{\mathbb R}\mathcal A\).

The exponential series terminates. Bounding its terms and applying
the same estimate to \(-Y\) gives
`exists_coverAlgebraicScale_coverExp_opposite_le`. The algebraic scale
of the lifted exponential is at most \(C(1+\|Y\|)^d\), where \(C\)
is independent of \(Y\).

For a minimal pair the estimate in `CoverSplitCoordinateGrowth` bounds
\(\exp(\|X\|/B)\) by a constant times that scale, with \(X\) the split
coordinate of the lifted exponential. If \(\ell\) is a continuous
real-linear complex functional with \(\|\ell\|\le L\), then
\(\operatorname{Re}\ell(X)\le L\|X\|\). The function
`coverOppositeParameterFactor` is \(\exp(\ell(X))\).
Taking a nonnegative integer
\(m\ge BL\) gives a polynomial bound of degree \(dm\) for
\(|\exp(\ell(X))|\), uniformly in \(\ell\). This is
`exists_norm_exp_coverSplitCoordinate_opposite_le`.

These are derived growth estimates for the exponential factor in the
opposite-chart argument of Bernstein–Krötz,
*Smooth Fréchet Globalizations of Harish-Chandra Modules*,
arXiv:0812.1684v3, Theorem 12.2, pp. 57–58.
