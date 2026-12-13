# Right translation of normalized Eisenstein limits on compact-finite sections

`kpEisensteinLimitEquivarianceKFiniteProperties` proves the result for the specified restricted product cover with finite coefficient group. The argument combines compact averaging with the single-section continuation theorem. It allows arbitrary right translation by \(h\) as long as both given sections belong to the prescribed space.

Let \(B\) be the preimage of the full standard compact subgroup. It is compact by properness of the cover projection. Fix \(g\) and compare the functions on \(B\)
\[
  k \longmapsto N(f)(gkh), \qquad k \longmapsto N(f')(gk).
\]
`kpEisensteinProjectedContinuation` gives their continuity. By `eq_of_finiteWeights` it suffices to compare their Haar integrals against each finite weight \(w\). The same continuation result identifies these integrals with the normalized limits of the corresponding meromorphic averages of the Eisenstein series.

Write \(F_b(\nu)\) for the flat deformation of a section \(b\). By hypothesis \(F_{f'}(\nu_0)(x)=F_f(\nu_0)(xh)\). To compare the averages away from \(\nu_0\), `exists_projectedFlatFamily` constructs
\[
 v(\nu)(x)=\int_B w(k)\exp\Big(\sum_j\Delta_h(xk)_j(\nu_j-\nu_{0,j})\Big)f'(xk)\,dk,
\]
where \(\Delta_h\) is the Iwasawa height increment. Then \(F_{v(\nu)}(\nu)\) averages \(x\mapsto F_f(\nu)(xh)\), and \(F_{v(\nu_0)}(\nu)\) averages \(F_{f'}(\nu)\).

The height profile and averaging preserve the underlying smooth inducing conditions. Each average is finite under \(B\), hence under the archimedean compact preimage. Moreover, finite level and archimedean compact finiteness of \(f'\) give finiteness under \(B\) by `finite_standardCompactPreimage`. This makes the span \(W\) of all \(v(\nu)\) finite-dimensional. Every vector in \(W\) satisfies the section hypotheses, and the point evaluations of \(v\) are entire.

On the nonempty open convergence set use `kpFlatEisensteinSeriesLinear` evaluated at \(g\) as a linear form on \(W\). Termwise integration from `kpEisensteinProjectedContinuation` and the two flat identities identify the meromorphic averages there with this form evaluated on \(v(\nu)\) and \(v(\nu_0)\), respectively. For each fixed vector in \(W\), the assumed holomorphic normalization gives the required limit along the common domain. Now `eq_normalizedLimits_of_finiteFamily` expands in a finite basis and uses meromorphic uniqueness to give equality of the two normalized limits. This proves equality against every finite weight. Evaluating the equal continuous functions at the identity of \(B\) proves the claim at \(g\).

`kpEisensteinLimitEquivarianceKFinite` specializes the result to the Kazhdan–Patterson data with finite group of roots of unity. The comparison itself does not use the positive chamber condition at \(\nu_0\) or injectivity of the central character.
