# From orbital masses to the induced character

`CoverInduced.induced_value` combines the abstract compact trace calculation with class detection and a local orbital mass identity. For a closed semidirect triple, write \(\pi:P\to M\) for the continuous projection and suppose \(d_j=t_j^{-1}xt_j\in M\). Assume a compact open factor \(K\), admissibility of the Levi, parabolic and induced representations, and a parabolic action given by inflation times the locally constant factor in the orbital integral.

Choose measures by `normalized_factorization`. Apply `HasTwistedCharacterValue.exists_saturation` with identity intertwiner and identity automorphism. This gives open conjugacy-saturated regions \(S_j\) on which the Levi distribution has the given constant densities \(a_j\).

Suppose \(p=kxk^{-1}\in P\). Class detection provides a cut \(Q_j\) containing \(p\) with \(y=kt_j\in P\). Then \(p=y d_j y^{-1}\) and \(\pi(p)=\pi(y)d_j\pi(y)^{-1}\in S_j\). The union of \(Q_j\cap\pi^{-1}S_j\) is open. Compactness of \(K\), through `exists_nhds_forall_proj_mem` with identity projection on the parabolic, extends this containment uniformly to a neighborhood of \(x\).

Intersect that neighborhood with the one from the orbital mass hypothesis. On tests supported there, `trace_windows` and the mass identities give density \(\sum_j w_j a_j\). `hasTwistedCharacterValue_of_hasLocalValue` and `hasTwistedCharacterValue_one_iff` pass from this calculation for one Haar measure to the ordinary character value. For an empty index set the open union is empty, the localized trace vanishes and the same proof gives zero.
