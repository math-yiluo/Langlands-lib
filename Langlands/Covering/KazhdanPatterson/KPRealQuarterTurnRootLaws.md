# Root laws of the retwisted real quarter turn

`KPRealQuarterTurnRootLawsStatement` concerns a central extension of the real general linear group with kernel killed by \(n\), its map \(\iota\) to a group of arguments, and an adjacent pair \(i,j\). Let \(a(t)\) be an additive lift of the diagonal with entries \(e^t,e^{-t}\) at these two positions and ones elsewhere. Suppose \(F\) is invariant under the lifted upper unipotents and satisfies `KPRealRootLaws` for the real character data \(d\). Let \(M\) be a selected local continuation for the root integral with a monomial lift of the swap. Fix \(\nu\) with
\[
-1 < \Re(d.\mathrm{exponent}+n(\nu_i-\nu_j))
\]
and take \(\nu'\) with the two coordinates interchanged. For \(\Delta\eta=\eta_i-\eta_j\), suppose \(R_\eta\) is invariant under those unipotents and transforms by \(\exp((\Delta\eta-\Delta\nu')t)\) under left translation by \(\iota(a(t))\). Then \(R_\eta M_\nu\) satisfies `KPRealRootLaws` for the inverse character data.

This is the reverse root covariance used by `kpRealQuarterTurnInverse`. The proof `kpRealQuarterTurnRootLaws` obtains unipotent invariance from `kpRealQuarterTurnUnipotent`. Conjugation by the monomial lift takes \(a(t)\) to \(a(-t)\). Indeed, diagonal permutation proves the projected formula, and `pow_eq_of_map_eq_of_central_kernel` at \(t/n\) removes the possible central discrepancy. Thus `kpRealQuarterTurnCovariance` gives the original coroot multiplier evaluated at \(-t\), times the Jacobian \(\exp(2t)\). Multiplying by the transformation factor of \(R_\eta\) cancels the dependence on \(\Delta\nu\), leaving the exponent \(-d.\mathrm{exponent}/n+\Delta\eta+1\).
