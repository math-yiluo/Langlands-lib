# Regular elliptic comparison on common windows

`kpRootOrbitalSum` is the sum, for $a\in\mu_n(K)$, of ordinary orbital integrals at $x$ of the tests $g\mapsto F(ag)$. The same orbital measure from a compatible system $d$ is used for every summand. The definition is a `tsum`, and the comparison uses it for positive $n$ where the index type is finite.

`KPTraceCoverData.elliptic_power_period` assumes $x$ is regular elliptic and $x^n$ regular semisimple. It uses one orbital identity

$$
\alpha\sum_a O_x(F(a\,\cdot)) = \beta O_x(U_x),
$$

where $U_x$ is `powerOrbitExtension` of the covering test $U$. For compact windows eventually containing the quotient image of each compact set, the period of $[ax]$ equals the ordinary period of the translated test at $[x]$. The covering period at $[x^n]$ equals the ordinary period of $U_x$ there. Each ordinary period stabilizes at its orbital integral times the same centralizer covolume by `kpElliptic_period_stable`. Finiteness of the roots gives simultaneous stabilization and hence the weighted period identity.

`KPTraceCoverData.elliptic_period_comparison` applies this argument in rank at least two under Mezo's first assumption. It assumes anti-genuineness upstairs, finite ordinary class support and the displayed orbital matching for each regular elliptic $x$ and each compatible system. The power remains regular elliptic by `kpElliptic_power_iff`. The measures exist by `kpTrace_linear_measures`. Nonpowers eventually vanish upstairs by `elliptic_nonpower_zero`. The class kernels vanish outside their fixed finite supports. Thus `kpEventually_sum_elliptic` gives eventual equality of the weighted regular elliptic sums on the two sides. The conclusion concerns only the regular elliptic contributions and is conditional on orbital matching.
