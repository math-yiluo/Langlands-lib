# Pointwise character sums in finite adelic coordinates

For a finite place $v$, `kpSectionSelectedFactor` transports the anti-genuine projection of a test $u$ on the twisted local cover to the adelic coordinate after multiplying it by $|\mu_n(K_v)|$. If $j$ is the coordinate equivalence to the twisted cover, `kpSectionSelectedFactor_apply` computes the resulting test $U$ by

$$U(j^{-1}z)=\sum_{a\in\mu_n(K_v)}u(\iota(a)z)\epsilon_v(a).$$

The multiplier cancels the inverse cardinality in `antiGenuineProjection`.

`KPSectionPointwisePair.to_finite` uses this computation in the pointwise criterion for orbital matching. The coordinate homeomorphism preserves local constancy and compact support, and the selected factor already transforms by the inverse coefficient character. This gives all the conditions in `KPSectionFinitePair`.

`exists_kpSectionFinitePair` applies the result to the detecting pair from `exists_kpSectionPointwisePair`. The local cocycle has the required torus law by the finite-place diagonal formula, and the chosen Hilbert pairing is the inverse arithmetic pairing. Consequently every matrix with regular semisimple power admits a matching pair whose linear test detects it. No condition on the residue characteristic is used here.
