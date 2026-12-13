# The forward integral on a standard Kirillov orbit

`HasAdjacentForwardFactor` records an evaluation of the equal-rank integral of rank \(n+1\) with normalized last-row test at positive level \(j\). Both functions are right invariant at that level. On the embedded rank-\(n\) principal level \(l\) they take values \(a,b\), and the second restriction vanishes off the corresponding unipotent orbit. For every complex parameter the integral must converge absolutely and equal
\[
  \kappa\,\nu_0(O_{n,l})\,ab,
\]
where \(\nu_0\) measures the smaller quotient and \(\kappa>0\). The two levels can be chosen independently. Scaling the smaller measure by a positive constant divides the factor by that constant.

For \(n\ge 1\), `hasAdjacentForwardFactor_succ` derives this formula from `equalRankNormalizedLastRowReduction` under its measure compatibility, conductor and principal orbit mass hypotheses. In the reduced corank-one integral each point of the orbit admits a principal level representative with determinant of norm one. The integrand is therefore the constant \(ab\) times the orbit indicator. The compact open orbit has finite mass, giving both convergence and the asserted value.
