# Polarization at a geometric point

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.1.4
(pp. 111–112), describes a polarization by its radical and also by
the pairing it induces on the abelian part. This file states the
equivalence at a single geometric point. It also records why the
radical test is independent of the Chevalley quotient, using the
uniqueness discussed in §7.1.5.

Let \(G\) be a smooth connected commutative group of dimension \(d\)
over an algebraically closed field \(k\), and let \(\ell\) be prime
and nonzero in \(k\). Let \(q:G\to A\) be a smooth surjection onto
an abelian variety of dimension \(a\) with smooth connected affine
kernel \(R\). Write \(V\) for `CommGroupScheme.TateSpace` with
\(\overline{\mathbf Q}_\ell\) coefficients.

For a bilinear form \(\omega\) on \(V(G)\), `IsTatePolarizationAt`
requires alternation and equality of the left radical with the image
of \(V(R)\to V(G)\). Alternation makes the two radicals equal.
`GeometricTatePolarizationStatement` asserts that this condition holds
if and only if there is a unique nondegenerate alternating form \(b\)
on \(V(A)\) satisfying
\[
  b(V(q)x,V(q)y)=\omega(x,y)
\]
for all \(x,y\). The quotient space is finite dimensional, so
nondegeneracy means the induced pairing is perfect. The statement
also asserts that replacing \(q\) by any other geometric Chevalley
quotient of \(G\) gives the same condition on \(\omega\).

The étale-local existence of a form on the relative Tate sheaf
involves compatibility across points and is separate from this
criterion on a single fibre.
