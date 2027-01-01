# Unfolding the period of a correlation

For compactly supported continuous tests on a locally compact second
countable Hausdorff group $H$ with locally finite measure $\mu$,
`splitGroupCorrelation` is the test
$$
  C(f,g)(a)=\int_H f(az)\overline{g(z)}\,d\mu(z).
$$
Continuity follows by restricting the integral to the compact support of
$g$. The support lies in the product of the closed support of $f$ with
the inverse closed support of $g$.

For a discrete subgroup $\Gamma$, write $Pf(\Gamma z)=\sum_{a\in\Gamma}
f(az)$ and similarly for $Pg$. When $Pf$ and $Pg$ are given as compactly
supported continuous quotient tests and $\nu$ is a compatible quotient
measure for $\mu$ and counting measure, `period_splitGroupCorrelation`
proves
$$
 \sum_{a\in\Gamma} C(f,g)(a)
 =\int_{\Gamma\backslash H} Pf(q)\overline{Pg(q)}\,d\nu(q).
$$
`finite_twistedKernel_support` with identity twist supplies a single finite
set of indices over the support of $g$. This permits the interchange in
`tsum_splitGroupCorrelation`. Apply the quotient integral formula to
$Pf(\Gamma z)\overline{g(z)}$, pull the invariant factor out of the
average and use `quotientAverage_count_star_eq` for the remaining factor.
