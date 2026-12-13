# Matching of exponential Weyl numerators at a real wall

This module derives the normal derivative comparison needed for the real-wall
argument in Knapp, *Representation Theory of Semisimple Groups* (1986),
printed pp. 434–436. It uses the Casimir equation in
`RealCartanCasimirMatching` and allows independent choices of denominator
on the two Cartans. Consequently the answer includes a nonzero constant.

For a real root triple $P$, `wallNumerator` is the exponential sum
$$
  \sum_w a_w \exp\bigl(\lambda_w(z)+u r_w t\bigr),
$$
where $\lambda_w$ is the restriction of $w\nu$ to the real root kernel,
and $r_w$ is its split rate on `P.splitNormal`. The normal parameter $u$
is $2$ on the coroot ray and $2i$ on the compact ray.

Suppose a function has a regular Casimir representative, and a point of a
rank-one real wall in one theta-stable Cartan is also in a second theta-stable
Cartan with the specified compact direction. `normal_matching_of_numerators`
assumes smooth formulas for the two Weyl numerators for positive $t$ near
$(0,0)$. It compares their normal derivatives along the common wall after
multiplying the formulas by nonzero constants. To see this, one may replace
the given function by its representative inside either numerator. On regular
points this follows from equality, and at singular points it follows from the
denominator square identity. The two rays in the rank-one coordinates are
$(0,0,t)$ and $(t,-t,0)$. Their quadratic invariants are $t^2$ and $-t^2$.
`RealCartanWallHalfDensity` therefore identifies the regularized weighted values
on these rays with the numerators times constants. Pulling back both germs by
$(z,q)\mapsto(z,\sqrt{|q|})$ gives the hypotheses for ray matching.

Finally `sliceWallDerivative_matching` assumes the displayed exponential
formulas on the two positive half-neighborhoods. Multiplying such a sum by $c$
gives `schmidCartanWallFormula` with constant multiplier $cu$. The derivative
calculation in `SchmidCartanRadialMatching` gives $cu$ times the corresponding
`sliceWallDerivative`. Dividing the two nonzero factors gives the asserted
proportionality throughout a neighborhood of zero in the wall.
