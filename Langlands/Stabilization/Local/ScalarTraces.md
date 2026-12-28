# Scalar central action in tempered twisted traces

Let \(M\) be a twisted source over a characteristic-zero nonarchimedean
local field, with unitary character trivial on the fixed rational centre.
Let \(A\) be a fixed split component. A `WeightedPadic.TemperedOmega`
is allowed to have finite length greater than one.

`ScalarTraces.Statement` assumes `WeightedPadic.TemperedTraceStatement`.
It asserts that for each such tempered representation \(\tau\) there
is a finite list of unitary twisted models \(\pi_i\) such that, on all
compact locally constant tests,
\[
  \operatorname{tr}\tau(f)=\sum_i\operatorname{tr}\pi_i(f).
\]
Each \(\pi_i\) has the same trace distribution as some tempered
representation and \(A(F)\) acts on it by a single unitary character.
The list allows multiplicities. The family `spectrum` is defined by
equality of trace distributions with tempered representations. No
identification of representations from equality of traces is asserted.
The finite sum implies `OrbitDetection.ScalarSpan` for this family.

This is a derived step in using split central characters in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, p. 1233, proof of (8). The conventions for representations
and the tempered kernel input come from Waldspurger, *La formule des
traces locale tordue*, arXiv 1205.1100v2, §2.5, pp. 36–37 and
§§5.5–6.1, pp. 126–128. Finiteness in this assertion is for a single
tempered character. Uniformity at a level enters separately through the
virtual inducing orbits.
