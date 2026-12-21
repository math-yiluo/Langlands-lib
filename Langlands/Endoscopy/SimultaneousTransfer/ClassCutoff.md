# Localized transfer rows and the cuspidal gluing hypotheses

This is a sufficient geometric and analytic criterion for `LocalComparison`,
following the localization in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, I.4.12, p. 100. Use a [class chart](ClassChart.md)
with ambient space $T$ locally compact and zero-dimensional, and let
$\Omega$ be its closed locus. Assume the descent laws, coherence of source
measures and invariance of the discriminant under rational conjugation.

`ClassChart.pull` takes the inverse image of a clopen $V\subset T$ on the
source. This is an invariant clopen, so it cuts tests. At each regular row
$j$ the new value is

$$
 R_j(1_{\mathrm{source}^{-1}(V)} f)=1_V(\mathrm{value}(j)) R_j(f).
$$

Indeed `LocalMatching.row_congr` expands the linear combination of singleton
coefficients on the chosen transversal. Every summand is a scalar multiple
of a source orbital evaluation at a match. These matches have the same
parameter as the row, so the indicator is constant over the sum. For a
cuspidal test a nonzero row has parameter in $\Omega$ by `row_lands`.
Otherwise every contributing orbital evaluation would vanish by the
[necessary conditions for support](CuspidalSupport.md).

Given a compact open $U$ in $\Omega$, write it as the trace of an open
subset of $T$. Cover its compact image in $T$ by clopens contained in that
open subset. A finite subcover gives a clopen $V$ with trace $U$.
The row identity, `row_lands` and preservation of cuspidality now give
`cutoff`, including the zero value for rows with no label.

The remaining `Germs` hypothesis asks for one test on a neighborhood of
each parameter and for each cuspidal target family. It must match the rows
in $\Omega$ there and have zero ambient evaluations at all indicated proper
Levi points with parameter in that neighborhood. There is no condition on
the test away from it. In `comparison`, shrink the ambient neighborhood to
a compact clopen around the parameter and cut the test there. The resulting
test is globally cuspidal by `cuspidal_iff`, since the relevant orbital
integrals vanish inside the cut by hypothesis and outside by construction.
The row identity preserves the required matches on its trace. Combining
this with `cutoff` and the compact support bound from `ClassChart.support`
gives `LocalComparison`. This argument leaves the construction of the
invariant chart and the local solutions open.
