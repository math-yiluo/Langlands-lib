# Power traces on the linear infinite factor

`KPTraceLinearPowers S g a` describes the input to the power trace argument on the ordinary side of a spectral comparison as in Flicker–Kazhdan (1986), §20. The smooth compact kernels $g_j$ on the infinite adelic general linear group form a scaled power family for `ArchimedeanGL.leftHaarMeasure` with scale $a$, and $g_0$ acts nontrivially on the infinite factor of the linear summand $S$.

For this input `KPTraceLinearPowers.values` gives a sequence $u$ with $u_1\ne0$ and natural multiplicities satisfying `KPTracePowerValues` at the family's bound. For every $k\ge0$ the trace of `kpLinearInfiniteOperator` at $g_{2k+1}$ is $a u_k$.

The proof first obtains invariance of the chosen Haar measure under inversion by writing it as a multiple of `infiniteAdelicProductHaar` and using `isInvInvariant_infiniteAdelicProductHaar`. For a continuous unitary representation, each orbit is strongly measurable almost everywhere and the action preserves norms. The vectorwise integral identifies the actions of the kernels with the operators of `KPTracePowerOperators`. Nonvanishing at index zero implies nonvanishing at index one. The power trace expansion then applies since `kpLinearInfiniteOperator_traceClass` supplies trace class at that index. The proof uses the irreducible representation and integrated action from `KPLinearFactors`.
