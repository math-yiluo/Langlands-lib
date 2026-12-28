# Detecting finite-place cuspidal tests by traces

Fix a nonarchimedean twisted source \(M\) of characteristic zero, a
fixed split component \(A\), and a set \(E\) of unitary twisted
representations in the sense of `PadicTraceBound.Unitary`.

`OrbitDetection.Statement` uses the height lattice, tempered kernel and
inducing orbit statements `Weighted.HeightLatticeLaws`,
`WeightedPadic.TemperedTraceStatement` and `WeightedPadic.TraceOrbitsStatement`.
It assumes the character of the source is unitary and trivial on the
fixed rational centre. There are two further character hypotheses.

* `ScalarSpan` asks that the twisted trace of each tempered representation
  be a finite linear combination of traces from \(E\) with scalar unitary
  action of \(A(F)\). The combination may depend on the representation.
* `ProperInduction` concerns the individual induced actions occurring in
  a presentation by virtual inducing orbits. If the inducing Levi is
  proper and the normalized constant term of a compact test vanishes in
  the orbital quotient, its translates by \(A(F)\) have zero induced
  twisted trace at every inducing parameter. The hypothesis applies to
  every such presentation in the indicated height coordinates.

For each compact open level \(K\), the conclusion `EpsilonLift.Detects`
gives a single finite subset of \(E\) with scalar action of \(A(F)\).
On the span of central translates of bi-\(K\)-invariant cuspidal tests,
these traces detect the orbital class of a test supported on any one
height. The same subset works for every height.

With the results of `CentreHeights`, `EpsilonLift`, `EpsilonBound` and
almost compact reconstruction, the statement then gives a Haar integrable
representative of `Twisted.epsilon` when its class is cuspidal and
Schwartz for the traces in \(E\).

This is a local argument for the estimate in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1232–1233, proof of (8). The finite set here detects orbital classes
one height at a time. It does not count automorphic representations.
The spectral inputs use Waldspurger, *La formule des traces locale tordue*,
arXiv 1205.1100v2, §§2.5–2.6, pp. 36–38, §5.5, pp. 126–127 and
§§6.1–6.2, pp. 128–130. `ScalarSpan` and `ProperInduction` specify the
additional compatibility needed between these inputs and the normalized
local tests.
