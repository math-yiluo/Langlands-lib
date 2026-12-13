# The global character as an invariant manifold distribution

Given `HasGlobalCharacter R π μ`, `HasGlobalCharacter.manifoldTrace` from `AdmissibleTraceDistribution` is its linear trace functional on `ManifoldTestFunction` for the exponential atlas. The character distribution is the one of A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1, printed pp. 333–334. The module compares two formulations of its continuity and proves conjugation invariance.

## Distribution bounds

The given continuity is for tests on the open target of an exponential chart. Restrict it to tests supported in a fixed compact subset of that target. The absolute value of the resulting scalar functional is a continuous seminorm and thus is bounded by a constant times a finite sum of derivative seminorms. Increase this set of orders to an initial interval. For a manifold test supported in the corresponding compact set, passage to chart coordinates and back recovers the test, and `seminorm_toChartTest_le` bounds each of the derivative seminorms by its chart counterpart. The theorem `isDistribution_manifoldTrace_of_chartContinuity` thus proves `ManifoldTestFunction.IsDistribution` using the topology supplied by the real reductive group.

## Conjugation

`manifoldTrace_eq` identifies the trace with the operator trace of the integrated compactly supported weight. The Haar measure is right invariant by unimodularity. Changing variables by conjugation by $a$ shows that the operator of a conjugated test is $\pi(a^{-1})T\pi(a)$ for the original integrated operator $T$. Cyclicity of the trace cancels the two outer operators. This works for a nonunitary action because both operators are bounded and inverse to one another.
