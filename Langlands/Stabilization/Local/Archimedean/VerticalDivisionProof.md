# Transverse disks and rapid decay in vertical strips

`verticalDivision` proves [`VerticalDivisionStatement`](VerticalDivision.md).
Let $p:V\to E$ be the continuous additive map `re`, and let $F$ be analytic
on $p^{-1}(U)$ for $U$ open. If $PF$ is rapidly decreasing over every compact
subset of $U$, where $P$ is a finite product of affine factors with nonzero
complex linear parts, then so is $F$. In particular the estimate holds at
zeros of $P$, where the value of the holomorphic quotient is already given
by $F$.

This is an auxiliary estimate for the sum in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.8.3 (2), p. 1117,
with the vertical strips and polar equations of IX.5.2 (3)–(4), p. 1066.
In this application $p$ takes the real part. A product clearing denominators
on the tube under consideration suffices. The argument requires no global
finiteness of the polar hyperplanes.

## One factor

In `tube_one`, write $a(z)=\ell(z)+c$. Fix a compact $K\subset U$ and a
natural number $N$. Two applications of compactness give positive radii
$d,b$ such that the closed $d$-thickening of $K$ lies in $U$ and the closed
$b$-thickening is compact. The second uses local compactness of $E$. The
closed thickening $L$ of radius $s=\min(d,b)$ therefore has both properties.
Take $C$ with
$$
 (1+\|w\|)^N |a(w)F(w)|\le C \qquad (p(w)\in L).
$$

Choose $v$ with $\ell(v)\ne0$. Continuity of $t\mapsto p(tv)$ at zero
gives $r>0$ such that $\|p(tv)\|\le s$ for $|t|\le r$. By additivity,
$p(z+tv)$ then lies in $L$ for every $p(z)\in K$. Thus one radius works
for all centers, even when $p^{-1}(K)$ is unbounded.

Set $m=r|\ell(v)|/2>0$. Given such a center $z$, we seek $w=z+tv$ with
$|t|\le r$, $|a(w)|\ge m$ and $|F(w)|\ge |F(z)|$. If $|a(z)|\ge m$,
take $w=z$. Otherwise every $|t|=r$ satisfies
$$
 |a(z+tv)| \ge |t\ell(v)|-|a(z)| > m.
$$
The function $t\mapsto F(z+tv)$ is complex differentiable throughout the
closed disk by composition. The maximum modulus principle
(`Complex.exists_mem_frontier_isMaxOn_norm`) gives a point $|t|=r$ with
$|F(z+tv)|\ge |F(z)|$. Only the disk in
$\mathbb C$ enters this application, so $V$ can be infinite dimensional.

For either choice of $w$ put $B=1+r\|v\|$. The bound $\|w-z\|\le r\|v\|$
gives $1+\|z\|\le B(1+\|w\|)$. Hence
$$
 m(1+\|z\|)^N |F(z)|
 \le B^N(1+\|w\|)^N |a(w)F(w)| \le B^N C.
$$
Division by the fixed positive $m$ proves the desired uniform bound on
$p^{-1}(K)$.

## A list of factors

The empty product is one. For a list with head $a$ and tail product $Q$,
apply the induction hypothesis to the analytic function $aF$. Its product
with $Q$ equals $PF$, so $aF$ is rapidly decreasing on all compact subtubes.
Now `tube_one` removes $a$. This argument also removes repeated factors.
