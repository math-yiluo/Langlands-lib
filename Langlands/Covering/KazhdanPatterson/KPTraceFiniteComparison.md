# Comparison of finite regular elliptic expansions

`kpTraceFiniteExpansion` expresses a value as a sum of weighted geometric terms for every compatible measure system on a finite list of regular elliptic rational representatives. The list is distinct up to rational conjugacy and covers every rational orbit meeting the nonzero set of the test.

`kpTrace_finite_comparison` compares two such values on the determinant-norm-one group and the split quotient of the covering group. The expansions use cutoff averages of central tests. The ambient measure on the linear group is the projection of two-sided Haar on the covering quotient. The theorem assumes the rational central scalar description, the description of good rational regular elliptic elements as central multiples of powers, and anti-genuineness of the initial covering test. Two orbital hypotheses on the full central averages remain explicit.

* At regular elliptic roots whose powers fail to be regular elliptic, the linear orbital integral vanishes.
* At regular elliptic powers the lift is good and the two unweighted integrals match on the linear orbit space of the root.

The proof uses `KPTraceRegularMeasures` to choose compatible measures at every representative. `KPTraceClassSeries` converts each expansion to a summable class function, identifying its value at any regular elliptic representative. The transformation law passes through the cutoff, so `kpTrace_cover_support` gives the required covering support. For each exceptional root, central averaging and the first orbital hypothesis give cancellation over linear scalars. At the remaining roots the two scalar sums are terms of full averages by `KPTraceAveragedTerms`. Projecting the covering term by `kpTrace_good_term` gives the common measure on the linear quotient. The second orbital hypothesis gives equality after scaling by the centralizer volume. `kpTrace_geometric_sum_of_cancellation` then compares the original finite values.
