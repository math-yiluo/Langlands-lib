# Covering a set of bounded coordinate diameter

`TorusGrowth.integral_bound` is an elementary covering estimate for a group
$T$ with measurable multiplication and a left invariant measure $\mu$. Let
$l:T\to\mathbb R^d$ be any function. Assume that a set $U$ of finite measure
contains $s^{-1}t$ whenever $|l_i(t)-l_i(s)|\le 1$ for all $i$. Suppose
$R\ge 1$, $|w|\le R$, and $l_i(t)-l_i(s)\le 2R$ for every ordered pair in
the nonzero set $S$ of $w$.

If $S$ is nonempty, choose $o\in S$. For $t\in S$ the numbers
$l_i(t)-l_i(o)+2R$ lie in $[0,4R]$. Their integer parts give at most
$(\lfloor 4R\rfloor+1)^d$ possible indices. For each attained index choose
one representative $s$ with that index. Points with this index differ
from $s$ by less than one in every coordinate, so they belong to $sU$.
Unused indices may have arbitrary representatives. The empty set admits
the same cover with all representatives equal to the identity.

Each translate has measure $\mu(U)$ by left invariance. Subadditivity bounds
the measure of their union by $(5R)^d\mu(U)$. Restricting the integral to
this union and applying `norm_setIntegral_le_of_norm_le_const` gives

$$
\left\|\int_T w\,d\mu\right\|\le 5^d\mu(U) R^{d+1}.
$$

This argument only uses the coordinates to choose a finite cover, so
measurability of $l$ is unnecessary.
