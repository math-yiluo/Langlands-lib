# Rational orbit isolation with a fixed infinite kernel

`Langlands.TraceFormula.kpFiniteOrbitIsolation` proves `KPFiniteOrbitIsolationStatement`. Consider a test tensor on the adelic general linear group over a number field, with an arbitrary smooth compact kernel at infinity and a finite set of prescribed places. Choose a rational element regular elliptic at one of those finite places $v$. Use the positive torus and the character restriction hypotheses of the norm-one decomposition.

One can change the test at $v$ alone so that its closed support consists of regular elliptic elements inside any given open neighborhood of the rational element at $v$. Its orbital integral there is nonzero for all compatible measures. For every measure used in the positive average, any rational norm-one element whose conjugacy class meets the nonzero set of that average is rationally conjugate to the given element. The global average may vanish, for instance if another tensor factor is zero.

## Proof

Take a compact clopen neighborhood of the local element inside the given neighborhood and the regular elliptic locus. Insert its indicator as the first choice at $v$. Apply `positiveAverageOrbitSupport` to the closed support of this tensor. Its compact norm-one support bound remains regular elliptic at $v$, because the averaging leaves all finite components unchanged.

Apply `ordinaryOrbitIsolation` to that compact set to obtain a smaller compact clopen neighborhood. Replacing the indicator by the indicator of the smaller set can only decrease the support of the tensor. The same support bound therefore applies, and every nonzero value of the average has its local component in the smaller neighborhood. This gives the isolation assertion. The new local orbital integral is positive by `BaseChange.orbitalIntegralPositivity`.
