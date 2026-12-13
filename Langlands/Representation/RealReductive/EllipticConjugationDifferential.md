# Correcting the differential of conjugation

`EllipticConjugation.exists_corrections` supplies an elementary transversality
argument for estimating elliptic orbital integrals of functions invariant on
the right under the maximal compact subgroup $K$. Write $B$ for the invariant
trace form `lieAlgebraTraceForm`. It is positive definite on $\mathfrak p$
and negative definite on $\mathfrak k$ by positivity of the involution.

For each $x$, take the projection $P$ onto $\operatorname{Ad}(x)\mathfrak k$
along $\mathfrak p$. Indeed the map from $\mathfrak k$ to itself given by
applying $\operatorname{Ad}(x)$ and projecting back along $\mathfrak p$ is
injective by the two signs of $B$, hence bijective. In particular
$x^{-1}\exp(PU)x$ belongs to $K$.

All these projections lie in the compact set of linear maps satisfying
$PX-X\in\mathfrak p$ and $B(PX,PX)\le 0$ for every $X$. To see compactness,
homogenize the first condition to $QX-tX\in\mathfrak p$, retain the second
for $Q$, and impose $t\ge 0$ and $t+\|Q\|=1$. The resulting closed bounded
set has $t>0$ since $t=0$ forces $Q=0$. Its image under division by $t$
is precisely the stated set.

For $y$ with compact centralizer take any projection $D$ onto the fixed
space of $\operatorname{Ad}(y)$. The form is negative definite on this space.
Indeed `compactSubgroupConjugate` places the centralizer in $K$ by conjugacy,
so the conjugated fixed vectors generate one-parameter subgroups of $K$.
For every $P$ in the compact set, the map

$$U\longmapsto U-\operatorname{Ad}(y^{-1})U+PDU$$

has trivial kernel. For a kernel vector put $Z=DU$. Invariance gives
$B(PZ,Z)=B(Z,PZ)=0$. Thus $0\le B(PZ-Z,PZ-Z)=B(PZ,PZ)+B(Z,Z)$,
forcing $Z=0$. The kernel equation now gives $U=DU=0$.
This map is the linear term in the product of exponentials obtained by
multiplying $y^{-1}\exp(-U)y\exp(U)$ by $\exp(PDU)$ on the right.
