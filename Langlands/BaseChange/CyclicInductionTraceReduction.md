# From spherical compact traces to the fundamental lemma

`cyclicInductionTraceReduction` proves `CyclicInductionTraceReductionStatement`. The partitionwise comparison `CyclicInductionSphericalSlopeTraceStatement` implies the full `CyclicInductionFundamentalLemmaStatement`, with independent field universes. This is the assembly in Waldspurger (1991), VIII.4, using the coefficient comparison of VIII.1 and taking the trace comparison of VIII.3 as a hypothesis.

Apply `cyclicInductionMultiplicationReduction`. Write the resulting inducing matrix as multiplication by a primitive element in integral coordinates. If the inducing rank is \(m\) and the determinant order is \(a\), use the positive gcd \(s=\gcd(m,a)\) to write \(m=es\), \(a=ds\), with \(e>0\) and \(d\) coprime to \(e\). This includes zero and negative orders. The base rank is \(e(rs)\) for extension degree \(r\). Choose uniformizers and scaling elements of order \(-d\) separately in the two fields.

The norm kernel gives continuity of the character by `continuous_kappa_of_unramified`. The spherical Haar measures give volume one to the standard maximal compact subgroups. With the given compatible centralizer and quotient measures, `cyclicInductionGermExistence` supplies both expansions, and `cyclicInductionGerms` gives
\[
  \Delta(\gamma)g_F(\beta)=g_E(\beta)
\]
for every partition of \(s\). The factor here is `inductionTransferFactor` with the original generator and eigenunit in the multiplication setting.

`IsCyclicCompactGermExpansion.sphericalTrace` uses containment of the Iwahori subgroup in the spherical subgroup to evaluate an expansion on a spherical test. It retains the admissibility proofs and intertwiners of that expansion, including the signed pairing with every rotation test. This gives trace families \(t_F\) and \(t_E\) in representation universes \((u,v)\) and \((v,v)\). The trace hypothesis gives \(t_F(\beta)=t_E(\beta)\) for these very families. The trivial character on the inducing side gives the ordinary orbital integral. Distributing the factor through the base sum finishes the proof by
\[
 \Delta(\gamma)\sum_\beta g_F(\beta)t_F(\beta)
  =\sum_\beta g_E(\beta)t_E(\beta).
\]
