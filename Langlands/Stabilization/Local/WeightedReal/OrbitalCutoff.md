# Cutoffs after taking the orbital span

`OrbitalCutoffStatement` isolates the support and continuity argument for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3, p. 474, using the cutoff topology of V.1.2. The statement works at
fixed Haar coordinates.

Let \(Y\) be the test manifold on the Levi side, \(X\) the ambient test
manifold and \(A\) the ambient height space. The maps \(K:Y\to A\) and
\(H:X\to A\) are smooth. In the application \(K\) is the restriction of
the ambient height to the Levi space. Write \(B_b\) for multiplication by
the pullback of a smooth compactly supported height test \(b\) on either
manifold.

The family \(O_t\) consists of complex linear forms on the compact smooth
tests on \(Y\). Let \(J\) be a linear map from their span to linear forms
on compact smooth tests on \(X\). Suppose each \(J(O_t)\) is continuous for
`testTopology` and that both \(O_t\) and \(J(O_t)\) transform by the same
scalar \(b(h(t))\) under \(B_b\), for a given height \(h(t)\). These
hypotheses concern the individual generators. The application takes their
span to be \(D_{\rm orb}\), with no extension to \(D_{\rm géom}\) assumed.

For a linear form \(\delta\) on the Levi test space, `orbitalTestSupport`
is the set of points every neighborhood of which supports a test detected
by \(\delta\). Here a test is allowed if its nonzero set lies in the
neighborhood. The conclusion uses the support of \(\delta\) itself, so
cancellation in a presentation of \(\delta\) is taken into account.

For every \(\delta\) in the span, \(K(\operatorname{supp}\delta)\) is finite.
There is a unique linear assignment \(\delta\mapsto L_\delta\) of continuous
linear forms on `almostCompact E V H` extending \(J\) on compact tests and
satisfying
\[
L_\delta(f)=J(\delta)((b\circ H)f)
\]
whenever \(b\) equals one on a neighborhood of every point of
\(K(\operatorname{supp}\delta)\). Continuity is for `almostCompactTopology`,
which is induced by the family of all cutoff maps.
