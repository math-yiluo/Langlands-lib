# Comparison over all regular semisimple classes in rank two

On the rational quotient of the determinant-norm-one group let $D(r)$ be the ordinary diagonal period minus $n$ times the covering period on a translated split height window of parameter $r$. In `semisimplePeriodDifference` subtract from $D(r)$ the same difference of the singular periods. Thus a regular class on the ordinary side stays in the comparison even when its $n$th power is singular.

`tendsto_semisimplePeriodDifference` applies to compactly supported continuous tests in `kpJointSplitPair` for even degree and twist zero. It assumes split scalar matching at each infinite place, the stated Iwasawa and maximal compact hypotheses, the common diagonal measures and compatibility of Haar, counting and quotient measures. Fix the translation $b$. For all sufficiently large finite sets $S$ of finite places and all the indicated orbit evaluation data, the difference after removing singular periods has the expansion

$$
\frac{c}{2n}\left(2r E(I_0)-E(I_1)-D_S\right)
 + \sum_{d\in R} \mathrm{ordinaryRegularTerm}(F,\mu_N,d) + o(1)
 \qquad (r\longrightarrow +\infty).
$$

Here $c$ is `splitDegreeFactor`, $I_0$ is the ordinary split orbit integral, and $I_1$ sums the weighted integrals over the infinite places and $S$. The functional $E$ is `splitExcess` over the ordered pairs of distinct entries in the ordinary class support. It counts every pair with weight $n-1$ and adds one for each pair with equal $n$th powers. The term $D_S$ is `splitLocalDifferences` for the chosen orbit data. The set $R$ consists of the regular elliptic classes in the ordinary support with singular power.

The split part is the limit of `tendsto_regularPeriodDifference`. Anti-genuineness follows from the finite data of the joint pair. By `eventually_coverRemainderPeriod_eq_singular` the full covering remainder equals its singular part for large $r$. On the ordinary side `tendsto_ordinaryRemainderPeriod_sub_singular` gives the displayed elliptic sum since the windows are compact and exhaust the quotient. Adding these limits proves the formula. The singular periods themselves are left unevaluated.
