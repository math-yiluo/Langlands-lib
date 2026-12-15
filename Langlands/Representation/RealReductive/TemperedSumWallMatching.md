# Wall matching under finite sums and subtraction

`RealReductiveGroup.HasWeylWallMatching` imposes the local condition of
`RealCartanRootTriple.HasWeylWallMatching` at every rank-one wall of every
theta-stable Cartan. This tests the positive split and compact rays of each
real root triple with the absolute Weyl weight.

The equality of normal derivatives holds for any pair of smooth one-sided
extensions giving the prescribed values. Indeed, on a product neighborhood,
two extensions on the same side agree for positive normal coordinate, hence
so do their normal derivatives. Continuity of those derivatives at zero
gives uniqueness by the right limit.

Subtracting smooth extensions and their derivatives proves closure under
subtraction. On a full norm-one slice, equality to a finite sum on the
regular locus suffices for matching whenever all the summands match. Both
positive sides consist locally of regular points by `IsCartanWallChart.regular`.
Intersect the finitely many neighborhoods, sum the smooth functions, and
differentiate the sum term by term.

On a connected group with full norm-one slice and zero Lie split component,
`IsFiniteTemperedCharacterSum.hasWeylWallMatching` applies this result to
regular characters with trivial split character. Each summand is unitary on
the full group and satisfies the local matching theorem of
`UnitaryWeylWallMatching`. No common Casimir eigenvalue is required.
