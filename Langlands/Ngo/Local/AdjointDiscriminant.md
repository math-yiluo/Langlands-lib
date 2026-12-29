# The discriminant as an adjoint characteristic coefficient

Let \(G\) be an affine group scheme over a field \(k\) with a split pinning
and a characteristic map \(\chi\) given by Chevalley restriction. Write
\(r\) for the rank of the character lattice of its torus and \(\Phi\)
for the set of roots. Choose finite linear coordinates for the Lie algebra.
For any commutative \(k\)-algebra \(A\), let \(Y\in\mathfrak g(A)\) have
characteristic \(a\), viewed as an algebra map on the toral invariants.

`AdjointDiscriminantStatement` asserts
\[
  [X^r]\det(XI-d\operatorname{Ad}(Y)) =
      (-1)^{|\Phi|}a(\mathfrak D).
\]
Here the restriction of \(\mathfrak D\) to the toral Lie algebra is the
product of **all** the root linear forms. The sign comes from using \(XI-M\)
for the characteristic matrix.

This is a derived identity from Chevalley restriction and the torus weights
of the adjoint representation, using the conventions of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§1.1–1.2 and §1.10.1 (p. 20).
In the setting of Proposition 3.7.1 (pp. 46–47), the identity allows a
matrix rank estimate over the disc to bound the discriminant order.
