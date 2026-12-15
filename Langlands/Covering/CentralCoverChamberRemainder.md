# Rapid decay after removing one maximal constant term

For a weak positive chamber with bounded complementary coordinates,
`rootLog` compares the logarithms of the simple roots in an index $P$
with the number zero, indexed by `none`. A maximizer always exists.
`chamberRemainder` keeps $f$ for `none` and otherwise subtracts the
constant term along the maximal parabolic omitting the selected root.

`chamberRemainder_decay` proves rapid decay of this remainder for every
maximizing choice. The function is smooth, invariant by rational points
on the left and by a finite level on the right, with a common nonnegative
height exponent for its enveloping derivatives. The bound is uniform over
the given compact outer factors and finite projections, under the spanning,
chamber and complementary coordinate conditions of the theorem.

The proof adapts the height argument of `coverRelativeCuspidalRapidDecay`.
If zero maximizes, all coordinates are bounded and the estimate follows
from the identity derivative. Otherwise `constantTermRemainder_growth`
provides the zero average, invariance and derivative estimates needed for
`coverMaximalUnipotentDecay`. The logarithm of the torus height is bounded
above by an affine function of the largest root logarithm. Taking enough
directional derivatives offsets both the initial growth power and the
desired decay power. Summing the bounds for the finitely many possible
roots gives a constant independent of the maximizing choice.
