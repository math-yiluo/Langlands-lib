# A homogeneous basis over a graded subalgebra

`Langlands.CommutativeAlgebra.GradedFiniteFlatFreeStatement` states a
criterion for constructing a free basis in polynomial invariant theory. It
allows the polynomial coordinates to be supplied as an algebra equivalence
\(e:S\simeq k[X_i\mid i\in\sigma]\) over a field \(k\), so that a symmetric
algebra can be used directly. The subalgebra \(A\subseteq S\) must be closed
under all ordinary homogeneous projections transported by \(e\). If \(S\)
is a finite flat module over \(A\), the conclusion gives a finite basis of
\(S\) over \(A\) consisting of homogeneous elements in these coordinates.
No basis degree or cardinality is prescribed. The statement allows arbitrary
index types and fields.

The criterion is derived from graded generation and the equational criterion
for flatness. In a minimal finite homogeneous generating set, any relation
has coefficients vanishing at the origin. Indeed, projection to the degree
of one generator would otherwise express it in terms of the others.
Flatness factors a relation through base-ring relations, and re-expanding
the auxiliary elements gives a matrix reducing to the identity at the
origin that kills the coefficient vector. Its determinant is nonzero, so
the relation vanishes over the domain \(A\). This module specifies the
criterion without proving it.
