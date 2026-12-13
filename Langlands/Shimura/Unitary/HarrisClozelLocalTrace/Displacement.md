# Bounding the displacement of a contributing vertex

`Bounded R g` means that the absolute values of the Cartan coordinates of
\(g\) are at most \(R\). Equivalently, both \(g\) and \(g^{-1}\) have
matrix level at least \(-R\). Bounds on minors, applied also to the inverse
factor, control changes of Cartan tail sums under left or right multiplication
by \(g\). Subtraction gives coordinate changes of at most \(2nR\).

The automorphism \(\theta\) from `quasiSplitInvolution` preserves the integral
group and principal congruence groups. The field automorphism preserves the
valuation, so on Cartan vectors \(\theta\) acts by reversed negation. In
particular it preserves height and negates determinant degree.

Let \(X\) represent \(x\) in the box of radius \(nr\), with \(r\le N^2\)
and \(N\ge1\), and set \(y=g\theta(X)\). For an intertwiner \(A\),
\(\rho(g)A\) takes the level-\(d\) fixed space at \(X\) into the one at
\(y\). If the diagonal block trace is nonzero, the block at \(x\) cannot
kill the average at \(y\). Each coordinate gap \(t\) of \(y^{-1}X\) thus
satisfies the inequality of [Vertices](Vertices.md). Its right side is at
most a constant times \(N^2\), by the coordinate change estimate and
invariance of height under \(\theta\).

Solving the quadratic inequality bounds the gaps linearly in \(N\).
The normalized determinant degree of \(X\) bounds the sum of the relative
coordinates independently of \(N\). Combining the two estimates and taking
inverses proves `diagonal_bound` for \(X^{-1}g\theta(X)\), with explicit
coefficient `distCoeff n R`. In rank zero there are no coordinates to bound.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
