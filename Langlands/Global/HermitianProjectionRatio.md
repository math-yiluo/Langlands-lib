# Line covolumes and the projected finite masses

Let $C$ be `frameCongruenceSubgroup` at an additive level $I$ and
$L$ its corresponding `frameLineCongruence`. For a normalized frame family
with finite fibers $ν$, write $q_0$ and $q_1$ for inverse evaluation at the
middle and first standard vectors. `HasFrameProjectionRatio` means that some
such family gives the specified real ratio

$$x=\frac{ν_0(q_0(C))}{ν_a(q_1(C))}.$$

Lean takes `toReal` of each mass before dividing. In particular, a nonzero
ratio forces a finite positive denominator.

For a rational unit $a$ and a level satisfying the weighted half-product
condition, `frameFiniteRatio_congruence` expresses `frameFiniteRatio` as

$$ρ(L)\,dp(I)\,ds(I\cap\mathrm{skew})\,x,$$

with all factors interpreted as real numbers. Indeed
`frameCongruenceSubgroup_null_mass` separates the three stabilizer
coordinates. By `finite_frameShift_volume` the shift mass introduces
exactly the absolute real determinant appearing in the denominator. The
determinant is nonzero by `det_frameMultiplier_ne_zero`.

For compact open $I$, `HasFrameProjectionRatio.finiteRatio` uses
`frameCongruenceSubgroup_plane` to identify the restriction to the common
plane. `HasFrameProjectionRatio.line_mass_eq` takes two unit coefficients
at the same such level with equal nonzero projected ratios and matching
finite line subgroup masses. Compactness and openness give positive finite
masses of the additive and line factors, so `HasFiniteFrameRatio.line_mass_eq`
applies. For a simple rational algebra in which every nonzero element is a
unit, a second-kind involution and the indicated twists, this yields equal
line domain masses with the real exponential densities normalized by the
transported skew bases. The equality of projected ratios and the matching
of line subgroup masses are hypotheses of this comparison.
