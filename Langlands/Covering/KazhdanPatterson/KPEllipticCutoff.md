# Stabilization of regular elliptic periods

These results concern a family of compact windows in the rational quotient of the determinant norm-one adelic group. The family eventually contains the image of any given compact set in the group. All periods use the same ordinary quotient measure, compatible with counting measure and the ambient Haar measure where specified.

For a rational scalar $a$, `kpRationalScalarTest` sends $F$ to the test $g\mapsto F(ag)$, using the rational embedding in the norm-one group. Its `period` lemma moves $a$ from the rational class $[ax]$ to the test on $[x]$ on **each** window. Multiplication by $a$ reindexes the conjugacy class bijectively, and the scalar commutes with the adelic conjugator.

For regular elliptic $x$, `kpElliptic_conjugators` shows that all conjugators taking $x$ into a given compact set eventually project into the window. The proof uses closedness of the adelic orbit and compactness of the rational centralizer quotient in `exists_isCompact_twistedConj_mem`. Left multiplication by a rational element preserves the quotient point.

* `KPTraceCoverData.elliptic_nonpower_zero` assumes rank at least two, Mezo's first assumption and anti-genuineness. A rational nonpower is bad by the good-element criterion. The compact set can be taken to be the projection of the support of the covering test. Both a contributing conjugator and its translate by any centralizer element then project into the window. The bad-class translation lemma gives eventual vanishing of the covering class period.
* `kpElliptic_period_stable` works over a nontrivial countably generated filter. Every term of the ordinary class kernel vanishes off sufficiently large windows, since rational conjugation can be absorbed into the conjugator. The window period thus eventually equals the full period. Applying `tendsto_rationalClassPeriod` identifies its constant value with the geometric term for any compatible centralizer measures.
