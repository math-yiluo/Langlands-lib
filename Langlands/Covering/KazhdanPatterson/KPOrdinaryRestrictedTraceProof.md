# Factoring the ordinary discrete weight

The proof `kpOrdinaryRestrictedTrace` treats every irreducible subspace of the canonical quotient on which a restricted test has nonzero trace weight.

First, `kpRankTwoResidualCommutativity_of_local` turns the assumed local commutator condition into commutativity on the residual space. Smooth adelic tests have trace-class compression there by `kpCanonical_traceClass_of_commuting`. The cuspidal and residual compressions combine by `kpDiscrete_traceClass_of_residual`. Compression again gives trace class on each irreducible subspace $P$.

Take the exact restricted factorization of $P$ and evaluate its box identity on a compact archimedean set with nonempty interior. Each finite integral subgroup has mass one, so cancelling the positive finite archimedean mass identifies the constant with $c$ from `KPOrdinaryHaarScale`.

The factorization initially holds on finite sets containing its exceptional set. Apply `trace_restrictedAdelicTest_corner` with no extra corner factors, using the bound of one on spherical fixed dimensions. This gives the desired product on the given set $V$ if there are fixed lines at all omitted places, and zero otherwise. Nonvanishing of a single weight forces the first case. The matrix chart transports the infinite factor and its isometric occurrence. Its integrated operator is trace class by `archimedeanUnitaryTraceClass`, and the vectorwise integral identifies it with `integratedKernel`.

Finally pull each prescribed finite occurrence back along the completion chart. Uniqueness in the factorization gives a linear equivalence with the chosen local factor. Invariance of the distribution under this equivalence and simultaneous change of variables for the test and measure give precisely the finite characters in the formula.
