# Lower bounds by lifting translations

These measure inequalities are derived from Fubini's theorem and translation
invariance to detect nonzero fibers when a map is affine in one variable.
Let $q:X\times Y\to Z$ be measurable, with $Y,Z$ measurable abelian groups
as in `translationLocus_bound`. Use a measure $\eta$ on $X$ and translation
invariant s-finite measures $\mu,\rho$ on $Y,Z$ respectively.

The set `translationLocus q W C` consists of parameters $x$ for which every
$w\in W$ has a lift $t\in C$ satisfying $q(x,t+z)=q(x,z)+w$ for all $z$.
Suppose $G\subseteq K$ is in that locus, $C+V\subseteq U$, and
$u-q(x,z)\in W$ for $u\in T$, $x\in K$, $z\in V$. For measurable
$G,K,V,U,T,W$, `translationLocus_bound` gives

$$\rho(T)\mu(V)\eta(G)\le
(\eta\times\mu)((K\times U)\cap q^{-1}(T))\rho(W).$$

For fixed $x\in G$, count pairs $(z,w)\in V\times W$ with $q(x,z)+w\in T$.
At fixed $z$ the allowed shifts have mass $\rho(T)$. At fixed $w$, a lift
translates the allowed inputs into $U\cap q(x,\cdot)^{-1}(T)$. Comparing
the two integral orders and integrating over $x$ gives the bound.

For continuous $q$ and continuous addition with $Z$ Hausdorff, the locus is
closed when $C$ is compact, by closed projection for each $w$ followed by
intersection. If almost every $x$ admits a continuous lifting function on
$Z$, then for compact $W$ and $K$ of positive measure, some compact $C$
gives a positive part of $K$ in this locus when $Y$ admits the compact
exhaustion used in `exists_positive_translationLocus`. Indeed each compact
image of $W$ lies in one exhaustion set and a countable union of null sets
is null. Neither argument requires jointly measurable choices of lifts.
