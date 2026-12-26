# Growth and contraction in a cocharacter chart

`chartContraction` proves [`ChartContractionStatement`](ChartContraction.md)
at its full universe generality. The argument follows the estimates of
[`Langlands.Endoscopy.SplitBC.splitContraction`](../Tempered/SplitContractionProof.md),
with one constant for the two directional bounds and a general equivariant
chart.

## Choice of the contraction parameter

The private lemma `bounds` chooses $\delta,A>0$ such that $tL$ contains the
closed ball of radius $\delta |t|$ about zero and lies in the closed ball of
radius $A|t|$. It uses openness of $L$ for $\delta$ and compactness for $A$.
Take $s$ so small that $|s|<1$ and $|s|CA\le\delta$, and set $t_n=s^n$, so
$t_n\to0$. By the lemma `small`, a ball of any fixed multiple of $|t_n|$
eventually lies inside the common neighborhood of zero where the chart is
defined and the direction tests hold (the predicate `Local`). The predicate
`Level` records the description
$K_n=a(t_n)e(t_nL)a(t_n)^{-1}$ at level $n$.

## Exhaustion and cofinality

Fix $u\in U$ (lemma `exhaust`). The conjugates $a(t_j)^{-1}ua(t_j)$ tend to
$1=e(0)$ by hypothesis. Applying the inverse chart gives an index $j$ with
$u=a(t_j)e(y)a(t_j)^{-1}$ and $y$ in that neighborhood, so $q(y)=y$. For
large $k$, the estimate
$\|d(t_k^{-1})y\|\le |t_k|^2 C\|y\|$ and $|t_k|C\|y\|<\delta|t_j|$ put this
new coordinate in $t_{j+k}L$. Equivariance then gives $u\in K_{j+k}$.

On the opposite side (lemma `cofinal`), write an element of $Q\cap K_n$ in
coordinates $y\in t_n L$. Now $q(y)=0$ and $\|d(t_n)y\|\le CA|t_n|$.
Continuity of the chart at zero puts its image in any prescribed open
subgroup for all sufficiently large $n$.

## The step conditions

For nesting on the positive side use $d(s^{-1})$ on a coordinate in
$t_n L$. Its norm is at most $|s|^2 CA|t_n|\le\delta |t_{n+1}|$.
On the opposite side use $d(s)$ on a coordinate in $t_{n+1} L$, obtaining
a norm at most $CA|t_{n+1}|\le\delta |t_n|$. In each case the new
coordinate and the old one represent the same group element at the
two levels by equivariance (lemma `change_level`).

Finally $S=d(s)(sL)$ is compact. Applying $d(s)$ to a coordinate of an
element of $U\cap K_{n+1}$ lands in $t_nS$ by linearity (lemma
`return_set`). The operator norm bound puts all these coordinates in the
common neighborhood for large $n$, so the direction test at level $n$ says
they are fixed by $q$.
