# Leading volume of real null stabilizer balls

Write $A$ for the finite-dimensional real algebra, $J$ for its skew space,
and $e\colon S\to J$ for a real linear isomorphism. The coordinate space of
`frameNullBall` is $S\times A\times S$ with the maximum norm. Given additive
Haar measures $dp$ and $ds$ on $A$ and $J$, `frameNullAddFactor` is the
positive real number

$$
 dp(B_A(0,1))\,ds(e(B_S(0,1))).
$$

For a line family with leading ball volume $c$ in dimension $\dim S$,
`frameNullBall_volume` gives the coefficient $c$ times this factor in
dimension $2\dim S+\dim A$. The measure is `triangularGroupMeasure` for the
line measure and the two additive measures. The identity
`frameNullBall_coordinates` makes the parameter map a product of the line
family, the identity, and $e$. The additive factors follow from
`hasBallImageVolume_id` and `hasBallImageVolume_of_equiv`.
`HasBallImageVolume.prod` multiplies the three limits and
`HasBallImageVolume.of_measurableEquiv` transfers the formula through the
coordinate chart. Positivity uses the additive Haar measure transported
back through $e$.

For a simple rational algebra and an intertwining coefficient,
`IsFrameLineTwist.exists_nullBallVolume` takes $S=\mathbb R^n$ in a chosen
skew basis. It applies `exists_lineHaar` to obtain $c=2^n$ with the stated
trace density, for all choices of additive Haar measures. In particular
the resulting coefficient has no dependence on the intertwining coefficient
when the original skew basis and the additive measures are fixed.
