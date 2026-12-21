# The two finite directions in a split compact chart

`LatticeQuotientStatement` derives the product quotient and index used by
`PolarizedPushStatement`. It treats the split case of the lattice calculation
in Varma, *On descent and the generic packet conjecture*, Notation 5.15 and
Lemma 5.17, p. 139, and Lemma 5.28, pp. 142–143, especially (5.16)–(5.17).
The dimension difference is explicit so the result can be applied before
identifying the centralizer modulus with the torus modulus.

Use the hypotheses of `TwistedLatticeStatement` with moving space $X\times Y$,
fixed space $T$, product lattice $L=(A\times B)\times C$ of compact open
additive subgroups and $\dim_F Y=\dim_F X+d$. Write $m=|2|_F$ for the
modulus of multiplication by two, $\delta=m^{\dim_F(X\times Y)}$ and
$D(x,y,z)=(2x,2y,z)$. For a chart $e$ strictly tangent to addition and
compatible near zero with negation on the moving space, and any sequence
$t_n\in F^\times$ tending to zero, the following hold for large $n$.

The images $J=e(t_n L)$ and $K=e(t_n D(L))$ are compact open subgroups
with $K\subseteq J$ and $\mu(K)=\delta\mu(J)$. The subgroup $K$ contains
all fixed points in $J$ and all $g\theta(g)^{-1}$ for $g\in J$. There are
finite abelian groups $R,S$ and a surjection $p:J\to R\times S$ with
kernel $K$. Each $(r,1)$ has a lift $e(t_n(x,0,0))$ with $x\in A$, and
each $(1,s)$ has a lift $e(t_n(0,y,0))$ with $y\in B$. Finally

$$|R|^2\delta=m^d.$$

This calculation uses no assumption that two is a unit of the ring of
integers. It supplies no character estimates on the lifts.
