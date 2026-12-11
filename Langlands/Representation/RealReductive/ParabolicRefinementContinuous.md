# The norm of currying in parabolic induction in stages

Let \(P'\) be the refinement of \(P\) by a parabolic pair \(Q\) of its
zero Levi and let \(f\) be a continuous covariant section for \(P'\).
`ParabolicPair.refinementCurry` sends \(g\) to the inner compact-picture
vector represented by \(k_0\mapsto f(gk_0)\) on \(K_0=K\cap M_P\).
The inner and outer covariance formulas show that these vectors form a
continuous covariant section for the outer induction. The inner compact
extension recovers \(m\mapsto f(gm)\) on all of \(M_P\), since the two
sections agree on \(K_0\) and obey the same inducing covariance.

The square of the norm of the curried section is the iterated integral
of \(\|f(kk_0)\|^2\) over \(K\) and \(K_0\). Fubini, right invariance of
Haar measure on \(K\), and the normalization of Haar measure on \(K_0\)
identify that integral with the square of the direct compact-picture
norm. This proves the norm identity for the continuous sections used in
induction in stages in Knapp, *Representation Theory of Semisimple
Groups* (1986), Chapter VII, §2, equation (7.5).
