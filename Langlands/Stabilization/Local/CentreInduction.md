# Central translation of a twisted induced trace

Let \(X\) be a twisted source over a nonarchimedean local field of
characteristic zero, \(L\) a parabolic chart with Levi source \(M\) and
\(A\) a fixed split component of \(X\). Write \(i\) for the Levi embedding.
For a tempered twisted representation \(\tau\) of \(M\), let \(P\) be
its normalized induction in a compact picture with height coordinates
\(e\). Write \(T_{P,\nu}\) for its integrated twisted trace.

The first assertion of `CentreInduction.Statement` says that an element
\(z\) coming from \(A(F)\) has the form \(i(m)\) with \(m\) central in
\(M(F)\). There is a tempered twisted representation \(\sigma\) on the
same underlying smooth representation as \(\tau\), with a compact
picture \(P'\) of normalized induction for which, for all \(\nu,f\),
\[
  T_{P,\nu}(f(z^{-1}\,\cdot)) =
  \frac{r(m)}{r(1)}\,\operatorname{phase}(e(H_M(m)),\nu)\,T_{P',\nu}(f).
\]
Here \(r\) is the positive root in the parabolic chart. This expression
keeps the ordinary inducing factor explicit. The assertion allows the
twisting operator to change.

`NormalizedTrace` expresses the unshifted character identity on tests
using the Haar measures and the character of \(L\). For admissible
characters and a full inducing lattice it identifies \(T_{P,\nu}(f)\)
with \(\tau.\mathrm{traceAt}(e,\nu)(g)\) when \(g\) is the normalized
parabolic integral of \(f\). The second assertion assumes this identity
and `WeightedPadic.TemperedTraceStatement`. It gives
`OrbitDetection.ProperInduction` for every system of trace orbits on
an admissible source. A test with zero constant class along the proper
inducing Levi has zero induced trace even after translation by \(z\).
The first assertion requires neither spectral input.

This is a derived step for the use of the fixed split centre in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, p. 1233, proof of (8). The normalization of induction and
the twists follow Waldspurger, *La formule des traces locale tordue*,
arXiv 1205.1100v2, §2.5 (3), p. 37 and §2.6, p. 38. The kernel input
uses §§5.5–6.1, pp. 126–128.
