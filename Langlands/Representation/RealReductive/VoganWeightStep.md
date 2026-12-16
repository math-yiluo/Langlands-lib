# Preserving an upper bound under a negative weight shift

For finite families $a,b$ of linear forms on a real vector space let
$A,P$ be the corresponding gauges, each the sum of the positive parts.
Suppose a permutation $\tau$ of the second index set satisfies
$b_{\tau i}=-b_i$. A `Maximizer` for a linear form $f$ specifies a
positive bound $D$ and a direction $x$ of equality in

$$
f(z)-P(z)/2\le D(A(z)+P(z))\qquad\text{for all }z.
$$

Given a finite set $T$ with $b_i(x)<0$ for every $i\in T$,
`Maximizer.shift` proves that $f'=f+\sum_{i\in T}b_i$ satisfies the same
inequality, with equality possible only where the old inequality was
an equality. `Maximizer.strict` gives strict inequality at $x$ if $T$ is
nonempty.

To prove the bound at $z$, choose $r\ge0$ with $b_i(rx+z)\le0$ for
$i\in T$, by summing the positive parts of $b_i(z)/(-b_i(x))$.
The difference between $P(rx)+P(z)$ and $P(rx+z)$ is a sum of nonnegative
terms by subadditivity. Each term is unchanged on negating its weight,
since $\max(p,0)-\max(-p,0)=p$. On $T$ the term is $\max(b_i(z),0)$.
The sets $T$ and $\tau T$ are disjoint by strict negativity at $x$.
Consequently, with $M=\sum_{i\in T}\max(b_i(z),0)$, we have

$$
P(rx+z)+2M\le rP(x)+P(z).
$$

Apply the old bound at $rx+z$, use this inequality and subadditivity
of $A$, then subtract $r$ times the equality at $x$. This yields

$$
f(z)-P(z)/2+M+2DM\le D(A(z)+P(z)).
$$

The shift at $z$ is at most $M$, and equality in the new bound forces
$M=0$ because $D>0$. This proves the equality assertion. At $x$ the
nonempty shift itself is strictly negative.

This internal calculation is designed for the shifts by complementary
weights in `VoganLieSubset`. It applies directly to the gauges of
`VoganWeightGauge`.
