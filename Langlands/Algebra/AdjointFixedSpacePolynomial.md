# An invariant polynomial positive on split abelian fixed spaces

Let \(L\) be a finite-dimensional real Lie algebra with central radical,
and let \(n=\dim L\). Choose bases of \(L\) and its center. The coefficient
of index \(i<n\) in the characteristic polynomial of
\(\operatorname{ad}(x)\) is homogeneous of degree
\(n-i\) as a polynomial in \(x\). It may vanish identically. Raising it
to \(n!/(n-i)\) and then squaring gives a homogeneous term of degree
\(2n!\), allowing the zero polynomial. Each coordinate of the central
projection is linear, so its \(n!\)-th power squared is homogeneous of
the same degree. `adjointFixedSpacePolynomial` sums these terms. The
polynomial function is invariant under Lie algebra automorphisms
fixing the center pointwise, because they preserve both
the adjoint characteristic polynomial and the central projection.

Suppose \(x\) belongs to an abelian fixed space complementary to the
range of the shifted automorphism. If the sum of squares vanishes at
\(x\), every coefficient below the leading term vanishes and
\(\operatorname{ad}(x)\) is nilpotent. The fixed-space criterion implies
that \(x\) is central. The central coordinates also vanish, and the
central projection restricts to the identity there, so \(x=0\).
Therefore the sum is positive on each nonzero vector in the fixed
space.
