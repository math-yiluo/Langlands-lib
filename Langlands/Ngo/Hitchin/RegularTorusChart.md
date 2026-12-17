# A torus chart on the regular locus and evaluation on test curves

In the proof of Proposition 5.5.1 of Ngô, *Le lemme fondamental pour les
algèbres de Lie* (Publ. Math. IHÉS 111, 2010), p. 98, the toral lift
and the chosen point of the splitting cover identify the centralizer
at the mark with the fixed torus. The following formulation uses this
identification over a varying regular test scheme.

For a test $V$ over the coefficient scheme $C$, `RegularTorusFrame`
consists of a lift to the toral scheme $T$ and a lift of its projection
to the curve to the splitting scheme $P$. The image of $V$ in $C$
must lie in the given regular open. A `RegularTorusChart` for $J$ with
character group $M$ gives, for each such frame, a multiplicative
bijection
$$
J(V)\simeq\operatorname{Hom}(M,\Gamma(V,\mathcal O_V)^\times).
$$
The chart is an input. Its naturality says that restricting a section and
both lifts pulls back every character value.

`RegularTorusChart.chart` gives the corresponding bijection on sections
of a specialized centralizer on a piece $L$ of a parameterized curve.
It first uses the point equivalence for base change of a group scheme.
`testPieceMap` is the projection of the pulled-back piece over the
coefficient scheme.

`RegularTorusChartStatement` concerns any separated curve and a mark over
the parameter scheme. The mark is a closed immersion and remains the
indicated marked section in a cartesian square on every parameter test.
For every framed piece $L$ and section $g$ of the specialized group on
it, evaluation of `testTransition` in the restricted chart gives the
pullbacks of the character values of $g$. This takes account of the
comparison between the twice pulled-back group and the specialization
on the test curve.
