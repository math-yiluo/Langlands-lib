# The infinite trace of a detected summand

`SpectrumTest.infiniteOperator` integrates the infinite factor of a spectral test on the archimedean representation supplied by the summand factorization. For the identity twist, a trace-class adelic operator with nonzero coefficient at a summand gives a trace-class infinite operator there (`infiniteOperator_traceClass`) with nonzero trace (`infiniteTrace_ne_zero`). The trace-class deduction uses a Haar measure at infinity.

## Origin and proof

The argument uses the restricted product decomposition of the operator and Schur's lemma. Write $T$ for the adelic operator, $T_\infty$ for the infinite operator, and $P$ for the summand. The images of bounded intertwiners from the infinite factor into $P$ span a dense subspace by `RestrictedTensor.span_boundedIntertwiners_eq_top`. Thus some such $J$ satisfies $TJ\ne 0$, since otherwise the compression to $P$ would vanish.

The splitting `exists_restrictedTest_split` expresses $T$ as a finite product of local operators composed with the integrated infinite action and a scaled tail projection. The tail projection commutes with the infinite action by invariance, and so do the finite operators since their local actions commute with the infinite action. Passing the projected intertwiner through the integral now gives $TJ=KT_\infty$ for an infinite intertwiner $K$. By irreducibility $K^*K$ is scalar, and the scalar is nonzero since $K\ne 0$. Thus $T_\infty$ is a scalar multiple of $K^*TJ$ and is trace class by the ideal property.

For nonvanishing, apply `SummandFactorization.operatorTrace_compression_heckeTests` with no extra Hecke places. The dimension dichotomy follows from the spectral test. If the infinite trace vanished, both branches of the formula would give a zero coefficient.
