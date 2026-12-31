# Cyclic order on the restricted constituents

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 329–332, the restriction from the larger Levi
to the smaller one has an orbit of length $\ell$. On p. 329 this number
is defined by the least positive exponent giving an equivalent conjugate.
The orbit is used in the pole comparison on p. 331 and in (7) on p. 332.
`LeviOrbitStatement` gives the algebraic restriction result for the
group-theoretic hypotheses involved.

Write $H$ for the larger group, $G$ for the normal subgroup, and
$K=G Z(H)$. Suppose $K$ has finite index and every coset is represented
by a nonnegative power of $\delta$. For any irreducible admissible complex
representation $\rho$ of $H$, its restriction to $G$ admits equivariant
coordinates $E$ with $m>0$ pairwise disjoint irreducible representations
$\pi_j$. In particular $G$ itself need not have finite index.

The permutation $\sigma$ given by $\rho(\delta)$ has one orbit, and
$m$ divides $[H:K]$. For every $j$ the map $n\mapsto\sigma^n(j)$
on $0\leq n<m$ is bijective. For every nonnegative $n$ and every $j,k$,
the following are equivalent.

* $\sigma^n(j)=k$.
* $E_k\rho(\delta^n)=A E_j$ for a linear isomorphism $A$.
* $\pi_j$ is equivalent to $\pi_k\circ\operatorname{Ad}(\delta^n)$,
  where $\operatorname{Ad}(h)(g)=hgh^{-1}$.

For $k=j$ these conditions are equivalent to $m\mid n$, so $m=\ell$.
The statement is independent of choices of measures. It leaves the
analytic discrete-series properties of the summands open.
