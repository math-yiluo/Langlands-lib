# Symmetry of translated products by the Gelfand trick

Let $G$ be a measurable group with measurable multiplication and a measure $\mu$ invariant under both left and right translation. Suppose $\tau$ is a measure-preserving measurable equivalence reversing products, and $\tau(g)\in KgK$ for a subgroup $K$ and every $g$. Let $\pi$ act by bounded linear operators on a complex Banach space. For a $K$-bi-invariant function $f$ suppose $x\mapsto f(x)\pi(x)v$ is integrable for every $v$ and the integral equals $Tv$ for a bounded linear operator $T$.

`kpTraceGelfand` proves `KPTraceGelfandStatement`. Under these conditions

$$
T\pi(g)T\pi(h)T=T\pi(h)T\pi(g)T
$$

for every $g,h$, the symmetry in `KPTraceSymmetricProducts`.

## Proof

Left and right translation in the defining integral give $\pi(k)T=T=T\pi(k)$ for $k\in K$. Hence $T\pi(g)T=T\pi(\tau(g))T$, and also $f(\tau(g))=f(g)$. Replace both translates on the left by their images under $\tau$. Expand the middle $T$ on a vector $v$ by its integral and move the outer bounded operator inside. This gives the integral of $f(x)T\pi(\tau(g)x\tau(h))Tv$. Substitute $x=\tau(y)$. The product in the middle becomes $\tau(hyg)$, which can be replaced by $hyg$ between the two copies of $T$. Integrating gives the right side on $v$.
