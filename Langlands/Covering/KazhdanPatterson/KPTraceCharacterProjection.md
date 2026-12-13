# Restriction to compatible characters in a summable trace identity

`KPTraceCharacterProjectionStatement` isolates the summation argument needed to select central characters in a weighted local comparison. Suppose that on a test space $X$ one has a summable identity $L(x)=\sum_i a_i(x)$. For every $j$ in an arbitrary index set let $\chi_{ji}$ have absolute value one. Suppose that for each $j,x$ there is a test $y$ with $L(y)=L(x)$ and $a_i(y)=\chi_{ji}a_i(x)$ for every $i$. Then

$$L(x)=\sum_{i\, :\, \forall j,\ \chi_{ji}=1} a_i(x).$$

In the intended application the scalars are ratios of character values and the test change is a normalized translation. The lemma only uses the stated identities and unit norms.

The proof `kpTraceCharacterProjection` starts with any subset of indices for which the identity holds for all tests. Fix $j$. Averaging the identities at $x$ and $y$ multiplies the summands by $d_i=(1+\chi_{ji})/2$. Induction gives the identity with multipliers $d_i^n$. Strict convexity gives $|d_i|<1$ whenever $\chi_{ji}\ne 1$. The original absolute values dominate each family. Dominated convergence therefore restricts the identity to indices satisfying this one condition. Induction imposes a finite set of conditions. A second dominated convergence argument along the directed set of finite subsets gives the simultaneous restriction, including for uncountable families of conditions.
