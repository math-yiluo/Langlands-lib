# Lifts over a separably closed field

`Langlands.Ngo.toralRegularPoints` proves `ToralRegularPointsStatement`.
A regular point $a$ witnesses nonvanishing of the discriminant in the
invariant ring. Apply the point assertion of
`Langlands.AlgebraicGeometry.AffineFreeLocus.freeLocus` to this
ring and the toral algebra. The Weyl group is finite by `weylOrderUnit`.
The algebra is finite over the fixed ring by `toralAlgebra_finite`.
By `toralWeylFree`, the difference ideal of any nonidentity element
contains one root form, hence the pullback of the discriminant.

The resulting ring lift agrees with $a$ on all invariants. Applying this
identity to scalars makes it a $k$-algebra lift. For two lifts, forget the
algebra structure and use the unique group element relating the ring maps.
The general formula precomposes with the inverse action, so inverting the
unique element gives the direct precomposition in the right action. The
inversion map is injective, giving uniqueness in this convention as well.
