# The orbital pairing on tests compact modulo the auxiliary centre

`OrbitalAuxiliaryDescentStatement` concerns the projection in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.1.10 (4), p. 214 and the orbital case of V.2.1 (6), pp. 496–497.
It uses `Transfer.Archimedean.CentralAverageStatement` as a premise for the
existence and surjectivity of the smooth test average.

For the actual auxiliary extension $J\to H$ with induced central torus $C$
write $i:C\to J$ for the inclusion and $\lambda$ for `S.χ`. The average
$$
 A f(y)=\int_{C(\mathbb R)}\lambda(c)f(i(c)y)\,dc
$$
lands in `auxiliaryTests S V`, the smooth functions transforming by
$\lambda^{-1}$ and supported over a compact subset of $H(\mathbb R)$.
For the span of the raw orbital forms upstairs with the indicated neutral
stabilizers and absolute convergence, the statement asserts integrability
and existence of a unique bilinear pairing satisfying
$$
 P(F,A f)=\int_{C(\mathbb R)}\lambda(c)F(f(i(c)\,\cdot))\,dc.
$$
Thus the character called $\chi$ in `centralCoefficient` corresponds to
$\lambda^{-1}$ after identifying the torus with its image. Here the measure
is on the torus itself. The conclusion concerns algebraic linear forms on
auxiliary tests. No assertion of continuity in an auxiliary test topology
or of stable or endoscopic descent is included.

The factorization rests on the support of each orbital generator. For a
generator at $x$, only translations meeting the support of $f$ on the
derived coset of $x$ can contribute. These parameters form a compact set
by `CentralTransportStatement`. Averaging over that set gives a compact
smooth test agreeing with the full average on the orbit of $x$. Continuity
of the generator permits interchanging evaluation with this compact
average. Hence it kills the kernel of $A$ after integration. Linearity
extends the argument to the whole span.
