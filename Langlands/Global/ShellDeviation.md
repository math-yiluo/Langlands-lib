# Summable errors from the first valuation shells

`Langlands.Global.IdealCount.ShellDeviationStatement` gives a sufficient
condition for summability of the local errors in a product of valuation
functions. It is an internal estimate for the passage from local integrals
to the absolute convergence required in an ideal expansion.

For each index $v$, let $W_v$ be a finite set of coordinates, of uniformly
bounded cardinality. The weights $q_{vi}$ lie in $[0,1/2]$. Give the order
vector $b$ probability $P_v(b)=\prod_i q_{vi}^{b_i}(1-q_{vi})$.
Assume that $H_v$ has a convergent weighted sum of positive value $m_v$ and
that the product of the $m_v$ over finite subsets converges to a nonzero
limit. Suppose $\sum_v t_v^2$ converges. Outside a finite set assume
$t_v,H_v\ge 0$, $H_v(0)\ge 1$, and, writing $e_i$ for `firstOrder i`,

$$
 q_{vi}\le t_v,\qquad q_{vi}(1-H_v(e_i))\le t_v^2.
$$

Then $\sum_v\sum_b |H_v(b)-1|P_v(b)$ converges. The weighted condition
covers a coordinate of weight at most $t_v^2$ by nonnegativity alone. For a
coordinate of weight $t_v$ it suffices to show $H_v(e_i)\ge 1-t_v$.

The criterion comes from counting the common mass of $H_v P_v$ and $P_v$
on the zero and first shells, together with unconditional convergence of
the logarithms of the masses.
