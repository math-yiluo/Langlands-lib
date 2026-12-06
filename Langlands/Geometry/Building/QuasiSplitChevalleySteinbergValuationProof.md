# Chevalley–Steinberg coordinates at the quasi-split Chevalley point

The theorem `quasiSplitChevalleySteinbergValuation` proves
`QuasiSplitChevalleySteinbergValuationStatement`. It identifies the coordinate values of
Kaletha and Prasad's Construction 6.1.17 with the values at the Chevalley point obtained
by descent in Construction 6.1.21. Both constructions are in *Bruhat–Tits Theory: A
New Approach* (2023), printed pp. 205–208, PDF pp. 236–239. The coordinate products
come from Construction 2.9.16, printed pp. 116–117, PDF pp. 147–148.
[Statement and source locators](QuasiSplitChevalleySteinbergValuationStatement.md)

## Split normalization

At the pinned split origin, the coordinate-one point for each simple root has value zero.
This follows from the formula for the pinning's normalized parametrizations and from
invariance of the value under inversion on a root group. Refinement of the pinning
identifies each simple coordinate-one point with one of those two choices.

Each simple reflection representative then fixes the split origin by the opposite-factor
reflection formula. The Chevalley system condition conjugates a coordinate-one point to
the coordinate-one point of the reflected root or its inverse. Induction by simple
reflections gives value zero at coordinate one on every root. The scalar that compares the
supplied parametrization with the normalized Chevalley parametrization therefore has
value zero. Additivity on products gives value \(\omega(t)\) at
coordinate \(t\). This formula transports along the torus isomorphism to the split
Chevalley origin over \(K\). Galois invariance of that origin gives the same value for each
simultaneously conjugated root and point.

## Products with one coordinate per conjugate

Factor the maximal split torus through its centralizer. A lift of a relative character
along this factor gives a relative root, and the set of its lifts is a single Galois orbit.
The conditions on the representative list enumerate the lift roots once in the chosen
order. The lower root function evaluates the torus restriction of the split family on the
extension of the rational point.

If the double of the relative character is absent, any split root restricting to a higher
positive integer multiple would give a relative root of that multiple over the base field.
Opposite-factor existence bounds the positive multiples by \(1\) and \(2\). Thus the
representative list gives the intrinsic ordered product of exactly the lift coordinates.
For \(t\ne 0\), their common value \(\omega(t)\) is finite. The torus restriction
theorem for a product of coordinates with a common finite value gives the R1 formula.
For the sum root \(\delta=\alpha+\alpha'\), its restriction is \(2a\). The same bound
on multiples excludes \(4a\), so the single-coordinate argument at \(2a\) gives the
double-root formula.

## Products on a multipliable line

For the value at \(a\), the conjugates of \(\delta\) enumerate pieces of three split
roots. The two roots over \(a\) in each piece are the images of \(\alpha\) and \(\alpha'\)
under the representative for that piece. Partner uniqueness makes the pieces disjoint.
Transitivity on lifts and uniqueness of a sum-root decomposition give coverage over
both \(a\) and \(2a\).

Write the points in a piece as \(X,Z,Y\) for the conjugates of
\(x_{\alpha'}(s'), x_{\delta}(t), x_\alpha(s)\), respectively. The sum root group
commutes with each of the other root groups in its piece, so the stipulated product
has the `PieceFamily.tripleProd` order \(XZY\). Its extension from \(k\) is fixed by
every Galois automorphism. For each piece, an automorphism carrying its first root
over \(a\) to its second exchanges the two roots and fixes the sum root. The
`swap_of_symmetry` identity sends \(Y\) to \(X\) and \(Z[X,Y]\) to \(Z\), where
\([X,Y]=XYX^{-1}Y^{-1}\). Split Galois covariance makes the two short-coordinate
values equal and gives the same sum-root value to \(Z[X,Y]\) and \(Z\).

For \(t\ne 0\), `PieceFamily.half_le` uses these equalities and the valuation formula
for the piece commutator to bound both short-coordinate values below by
\(\omega(t)/2\). All sum-coordinate values equal \(\omega(t)\), so
`PieceFamily.tripleProd_value` gives restricted value \(\omega(t)/2\).
For \(t=0\), every \(Z\) is the identity. The same symmetry forces \(X=Y=1\)
in each piece by `PieceFamily.eq_one_of_swap`. The root value and \(\omega(0)\)
are both \(\infty\), so both inequalities hold for every real \(r\).
