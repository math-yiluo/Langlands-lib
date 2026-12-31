# The middle cut for a nonsplit even orthogonal target

`PrincipalCuts.NonsplitNormChambersStatement` is a matrix criterion for
the empty label case of `NormChambers`. Its motivation is the relevance
condition on the double cosets in Xu, *On Mœglin's parametrization of Arthur
packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, pp. 946–950,
especially the discussion after Proposition A.4
(`xu-2017-moeglin-parametrization-pdf`, SHA-256
`ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
The Library specializes this condition in `PrincipalCuts.weyl`. For a
nonsplit even orthogonal group a middle cut has no target labels. The
matrix criterion below is an internal argument for comparing entry on
classes meeting the rational target.

Use a block shape $B$ on $n$ coordinates with integer block weights $w$.
Assume every weight is nonzero and reversal of the coordinates negates
the weights. In `PreservesPairing` the inverse is the transpose reflected
by reversing both indices, the isometry condition for the Gram matrix
with ones on the antidiagonal and zeros elsewhere. The first assertion
excludes every such isometry of determinant different from one from the
block Levi. This can also be used for the separation condition in
`SignedNormChambersStatement` when the change of orientation is an
isometry of determinant $-1$ in characteristic different from two.

For the second assertion, `NonsplitCoordinates` gives a representation
of the geometric target points by isometries of determinant one over a
normed field $K$. It includes a norm-preserving field map $f$ and an
isometry $c$ of determinant different from one. The image $y$ of each
rational point satisfies $yc=c f(y)$ with $f$ applied entrywise. The
intended example comes from an element of the Galois group acting
nontrivially on the discriminant extension.

Take the single source matrix coordinate of `MatrixChamberStatement`,
with its strict decrease, bounds and endpoint hypotheses on the weights,
nonnegative bound $b$ and scale $0<|π|<1$. On every common parameter
of the norm chart assume both matrix values are diagonal with nonzero
entries. The target entries are reciprocal under reversal. Each target
entry has the norm of some source entry. Then `NormChambers` holds for
any family of target tests indexed by an empty type. Equivalently, when
the target class meets a strong rational point, the source class cannot
enter the chamber. This assertion requires the stated coordinates and
descent equation. Constructing them for a particular group and norm chart
is separate from the criterion.
