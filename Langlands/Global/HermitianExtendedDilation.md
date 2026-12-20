# Dilation bounds on the extended Hermitian space

Let $2n$ be the real dimension of the diagonal block and $d$ the dimension
of the real skew space for an involution of the second kind. The normalized
dilation of a test sends $\phi(x)$ to $t^{n+2d}\phi(tx)$.
`adelicPlaneDilation` makes this change in the real coordinates and leaves
the finite coordinates fixed.

The proof extends the bounds in `HermitianFrameDilation` and
`HermitianAdelicDilation` to a diagonal block and a general compact finite
test set $U$. Rational levels in a fixed compact finite set that occur in
the real closed unit ball form a finite set, by `finite_rational_levels`
applied to the compact image of the ball. Continuity then separates the
nonzero levels from the origin by a positive distance. For measures
concentrated on their respective finite levels, this gives a decomposition
of `realPlaneMeasureSum` into a multiple of the zero chart measure and a
measure supported almost everywhere away from zero.

On the zero chart `hyperbolicChartIntegral_normalized` shows that the
integral after normalized dilation acquires a factor $t^{-n}$ when the
integrals exist and the scalar weight is finite and positive. This gives
the required inequality for $t\ge 1$. The proof treats zero and infinite
scalar weights separately through the formula for the Bochner integral
against a scaled measure.

Assuming temperate growth of the sum, both parts inherit an integrable
inverse power. `integral_dilation_bound` controls the part away from zero
with exponent $n+2d$, and controls the unscaled integrals on the zero part.
Together the estimates bound the absolute integrals uniformly on compact
families of real Schwartz functions for $t\ge 1$.
`adelicPlaneDilation_bound` lifts this estimate to an adelic measure whose
restriction to the finite set $U$ projects to the given real measure sum.
It applies to tests bounded in norm by the real family times the indicator
of $U$.
