# Factoring the null-vector stabilizer covolume

For a symmetric unit $a$, `frameNullDomain` pulls back the product of
`frameLineDomain` with two additive transversals $V$ and $Y$ through the
adelic null-vector chart. Write $U$ for the line domain and $\rho,dp,ds$
for the three coordinate measures. If the additive transversals satisfy
`IsFiniteAddTransversal` and both additive measures are s-finite,
`frameNullDomain_mass` gives a fundamental domain for the pullback of the
rational diagonal. Its mass in `adelicFrameNullMeasure` is
$$
  \rho(U)\,(dp(V)\,ds(Y)).
$$
This follows from the coordinatewise rationality criterion
`mem_rationalFrameNull_iff` and the exact product rule
`IsTriangularGroupChart.fundamentalDomain`. The additive data can be used
unchanged for different choices of $a$.

`frameNullInclusion_range` identifies the image of the inclusion with the
stabilizer for `frameOrbitProjection` at zero. The chosen representative is
the middle basis vector, and a group element fixes it exactly when its inverse
does. Continuity and injectivity give discreteness of the pulled-back rational
subgroup and hence countability.

Suppose the rational algebra is simple and every nonzero element is a unit,
the involution is of the second kind, and the frame family is normalized.
Take Haar measures $\mu,\rho$ on the ambient and line groups and additive
Haar measures on the translation spaces, with $ds$ s-finite.
`IsNormalizedFrameFamily.null_rectangle_ratio` applies to a zero-level orbit
rectangle with measurable ambient and base sets $R,O$, stabilizer side $E$,
and positive finite ambient and product masses. With $D$ the ambient rational
domain, $\kappa$ the transported stabilizer measure and $\xi_0$ the fiber
measure, the conclusion is
$$
 \mu(R)\,(\rho(U)\,(dp(V)\,ds(Y)))=\mu(D)\,(\kappa(E)\,\xi_0(O)).
$$
The line results of `HermitianLineVolume` give finiteness and right invariance.
`adelicFrameNullMeasure_invariant` supplies both invariances of $\kappa$.
These facts and the domain formula allow `rectangle_ratio` to be applied.
The formula assumes the rectangle and its mass bounds.
