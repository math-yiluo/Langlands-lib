# Averaging in tame parameters on a stable reduction fibre

`OriginFibre.TameParameters.exists_fixed` proves that a Galois-stable set $U$ admitting `TameParameters` contains a Galois-fixed point, given a tame grading. This is an internal descent argument for the geometric coordinates of `FacetOriginFibre`. It uses no group structure on $U$.

Let $K=F^{\mathrm{sep}}$, $G=\operatorname{Gal}(K/F)$, and let $N$ be the open normal subgroup in the parameters. Write $Q=G/N$ and use the absolute value `sepClosureValuation F` on $K$.

## Integral weights

By `TameFrame.exists_residueAut_average` there is a residue element fixed by $N$ whose conjugates indexed by $Q$ have sum one. Here we use the inclusion of the subgroup fixing the tame field in $N$. Take the Teichmüller lifts of the conjugates in the integers of the maximal unramified extension. The sum of these lifts reduces to one, so it is a unit. The depth-zero equivariance of the section, `LiftGrade.sectionAt_zero_apply`, shows that $g\in G$ permutes the lifts by left multiplication by $\bar g$ on $Q$. This is independent of the chosen representatives because $N$ fixes the residue element. The sum is invariant. Dividing by it gives weights $w_q$ with
$$
\sum_q w_q=1,\qquad |w_q|\le 1,\qquad g(w_q)=w_{\bar gq}.
$$

## Minimizing displacement

For a subgroup $H$ of $G$, `OriginFibre.fixedPolydisc H n` is the subset of $K^n$ defined by
$$
\{a\mid \forall i,\ |a_i|<1 \text{ and } \forall g\in H,\ g(a_i)=a_i\}.
$$
This is the open unit polydisc over $K^H$ in the coordinates of `OriginFibre.TameParameters`. If $H$ is open then $K^H$ has finite degree over $F$. In `compact_slice` the closed unit ball of $K^H$ is compact by finite dimensionality and local compactness. Intersect its image in $K$ with the open unit ball of $K$, which is closed by the ultrametric inequality. Taking the finite product gives `isCompact_fixedPolydisc`. This compact set contains zero.

Write $f$ for the coordinate map on $U$. For an open $H\leq N$ preserving $U$, equivariance for $H$ and injectivity identify the $H$-fixed points of $U$ with `fixedPolydisc H` in the given dimension. In `TameParameters.least_displacement` one can take any finite family $(s_q)$ of Galois elements. On this polydisc the functions $a\mapsto f(s_q f^{-1}(a))$ are Lipschitz with constant one in the supremum norm by `bound`. Thus some $H$-fixed point $x$ of $U$ minimizes
$$
c(x)=\big\|\big(f(s_q x)-f(x)\big)_{q\in Q}\big\|_\infty.
$$
For `exists_fixed`, take $H=N$ and choose a representative $s_q$ for each $q\in Q$. All $s_qx$ belong to $U$ by stability. If $c(x)=0$, injectivity gives $s_qx=x$ for every $q$, and the whole group fixes $x$.

## Strict improvement at positive displacement

Suppose $c=c(x)>0$. Put $z_q=s_qx$, so $g z_q=z_{\bar gq}$. Define $y$ by
$$
f(y)=\sum_q w_q f(z_q).
$$
Integrality keeps the coordinates in the open polydisc, and the sum-one identity bounds the distance to $f(x)$ by $c$. For every $g$ one can also write $f(y)=\sum_q g(w_q) f(g z_q)$ by reindexing. For $g\in N$ this shows that the coordinates are fixed, hence so is $y$.

Fix $g$ and apply `linear` at $x$ with radius $c$. The same linear map $L$ works for $y$ and all $z_q$. In each coordinate write $e(a)$ for the error in approximating $f(ga)-f(gx)$ by $L(g(f(a)-f(x)))$. In `improve` the proof expands the difference
$$
e(y)-\sum_q g(w_q)e(z_q).
$$
The linear terms cancel by linearity and the defining formula for $f(y)$. The constant terms cancel because the translated weights sum to one. The remainder is the corresponding coordinate of $f(gy)-f(y)$ by the reindexed formula. Every error is strictly smaller than $c$, so the integral weighted sum and its difference from $e(y)$ are also strictly smaller than $c$. Taking $g=s_q$ for each $q$ contradicts minimality. The supremum norm inequalities used here also hold for a polydisc of dimension zero.
