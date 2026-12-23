# Regular mixed moments with complementary cell integrals

`KPRankTwoRegularCellBalanceStatement` expresses the discrepancy between
two discrete traces using split orbits and two integrals on complementary
subspaces. It concerns the rank-two twist-zero cover of positive degree
$n$ over a number field with the specified roots of unity and compact
additive adelic quotient.

Use the topology and measure hypotheses of the statement. On the ordinary
side take the norm-one Haar measure transported by the adelic chart and
common centralizer measures for the split diagonal. Use the translated
split cutoffs $J(r)$ defined by the Iwasawa compact, torus restriction
and translate in the statement. On the cover take a finite right-invariant
automorphic quotient measure, a measure projecting to the norm-one Haar
measure and a finite-volume `CoverPeriodModel`. Use the same split Haar
measure $α$ on both sides and choose a family of `PeriodCells` on each
quotient.

Take selected finite tests satisfying `KPSelectedStarMatch` with all
outside places tame. Let $k$ be a continuous compactly supported
anti-genuine covering kernel factoring into the given finite tensor and
an infinite function $b$ supported on the regular semisimple locus in
every infinite coordinate. The smooth compact ordinary test at infinity
has function `kpArchRegularPullback C b`. Write $B_0$ for the restricted
ordinary action and $c_0$ for its split scale. On the cover the Haar
comparison $c_1$ from split coordinates to the full covering group is
positive. There is a bounded operator $B_1=(c_1/n) I(k)$ for the full
covering integral $I$.

Assume trace class of the discrete compression of $B_0$ and of $B_1$
precomposed with the genuine discrete projection. For each choice of
outside Haar measures and mixed word $l$, put $M=\mathrm{jointMomentScale}(V,l)$.
Let $W_0,W_1$ be the corresponding word operators, with the covering
letters given by `tameLetters`. Write $d_0$ for the discrete compression
trace of $W_0 B_0$ and $d_1$ for the trace of $W_1 B_1$ on genuine discrete
input. Form the cell integrals as follows.

* $L_0(r)$ uses $M^{-1}c_0 W_0 B_0$ precomposed with projection onto the
  orthogonal complement of the discrete spectrum, transported to the
  norm-one quotient and integrated over $J(r)$.
* $L_1(r)$ uses $W_1 B_1$ precomposed with projection onto the orthogonal
  complement of the genuine discrete spectrum, transported to the covering
  quotient and integrated over the preimage of $J(r)$.

The inserted tests give ordinary and covering kernels with a single split
average and `KPRegularOrbitBalance`. For their split pairs use $c$ equal
to the split degree factor divided by $2n$, and let $p$ sum the unweighted
ordinary split orbital integrals. For a finite set $S$ of finite places,
$q_S$ sums the ordinary weighted terms over the infinite places and $S$,
and $t_S$ sums the covering orbit weight differences over $S$. The value
$B=-Mc((n-1)q_S+t_S)$ stabilizes for sufficiently large $S$ under inclusion.
The asserted limit as $r$ tends to positive infinity is
$$
 M L_0(r)-Mn L_1(r)-rMc\,2(n-1)p
 \longrightarrow B-(c_0 d_0-Mn d_1).
$$

This is the balance obtained by removing the two discrete terms from
`KPRankTwoRegularWordPeriodSingleAverageStatement` using the ordinary
and covering word cutoff formulas. It leaves the evaluation of the
complementary integrals and the separation of individual central labels
open.
