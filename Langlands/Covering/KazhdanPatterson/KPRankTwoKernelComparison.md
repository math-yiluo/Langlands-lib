# Comparison of the integrated rank-two kernels

`KPRankTwoKernelComparisonStatement` is an internal sufficient condition for the operator comparison in the presence of ordinary fixed-level trace class. It formulates the comparison before choosing a cuspidal representation. It remains a hypothesis.

Use rank two, twist zero, even degree with the specified roots of unity, the compatible topological field identifications at the finite places and a finite nonzero invariant covering quotient measure as in `KPRankTwoOperatorComparisonStatement`. For all sufficiently large finite sets $V$, the complement must be tame. Given local splitting data and Haar measures for the twisted covers at $V$, the assertion asks for ordinary Haar measures at $V$ and Haar measures on the ordinary infinite group and the pure archimedean subgroup of the adelic cover.

For **each** smooth compact ordinary kernel $\varphi$ at infinity there must then be an integrable covering kernel $\psi$ at infinity. Write $B$ for `genuineArchKernel` applied to $\psi$. The assertion requires both of the following properties.

* `KPGenuineLevelTraceClass` holds for $B$ with the specified embeddings and tame outside level. This is the trace-class estimate on $PBQ_U$ for every inside open level $U$ described in `KPGenuineLevelSmoothing`.
* For any tuple of ordinary tests $f$ and anti-genuine covering tests $\tilde f$ at $V$ matching by `KPHeckeIntegralIdentity` with the twisted star map whenever the power is regular semisimple, there are two functions satisfying `RankTwoMoments.LineTrace` such that for every outside word $l$,
  $$T_B(\tilde f,l)+t_1(l)=U_\varphi(f,l)+t_2(l).$$
  Here $T_B$ is `genuineLevelTrace`, including `tameScale`. The ordinary side takes the trace of the discrete compression of `ordinaryWordOperator` times `kpAmbientTest`. The latter uses the spherical compression of the integrated correlation of $\varphi$. The two line terms may depend on the pair of finite tests.

`kpRankTwoOperatorComparison_of_kernels` combines this assumption with `KPRankTwoFixedLevelTraceClassStatement`. Enlarge the initial set of places so that the joint spherical projection on the given cuspidal realization is nonzero. After obtaining the measures, `exists_kpAmbientTest_ordinaryTrace` chooses $\varphi$ giving the required nonvanishing ordinary trace. Use the resulting $\psi$ for the genuine realization. The integrated action commutes with the finite translations by `genuineArchKernel_comm`. Distinct inside places commute, and each inside place commutes with each outside place, by commutation of the adelic embeddings. Thus `isGenuineTrace_genuineLevelTrace` supplies the genuine realization. The equality for matching pairs is precisely the assumed kernel identity.
