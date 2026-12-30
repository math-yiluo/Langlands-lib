# The elliptic Cartan contribution under exhaustion

`EllipticLimitStatement` isolates the $M=G$ case of the geometric
calculation in Waldspurger (1995), V.3, pp. 63–64. It uses the relative
cutoff of Arthur, *A local trace formula* (1991), p. 21, (3.5). We keep
the mass of the elliptic centralizer quotient explicit. Compare the
volume-one convention in Waldspurger, I.4, p. 45.

Assume `OrbitalBoundStatement` for normalized orbital integrals. Let $G$
be a connected reductive group over a nonarchimedean local field $F$ of
characteristic zero. Fix kernel data $P$ with coherent measures and a
regular semisimple Lie algebra element $x$. Write $T$ for its centralizer
on rational points and $\mathfrak t$ for its Cartan subalgebra. Take a
closed central subgroup $A\le T$ such that $A\backslash T$ is compact.
Use compatible orbit measures for $A$ in $G(F)$ and $A$ in $T$, with
the same Haar measure on $A$ and the group and torus measures of $P$.
Write $c$ for the resulting volume of $A\backslash T$.

Suppose every point of $A\backslash G(F)$ belongs to $U_k$ for all
sufficiently large $k$. Take real continuous compactly supported lifts
$b_k$ on $G(F)$ whose integrals over $A$ are the indicators of $U_k$.
For Schwartz–Bruhat functions $f,g$ on the Lie algebra, write $J_k$ for
the [fixed cutoff density](FixedCartanTrace.md) `fixedCutoffPair` at
$x$ with lift $b_k$. For any additive Haar measure on $\mathfrak t$,
each $J_k$ and the function
$$
V(z)=c\,J_P(z,f)\,J_P(z,g)
$$
are integrable. The densities $J_k$ converge to $V$ at every point and in
$L^1$, and their integrals converge to the integral of $V$. The normalized
orbital integrals and the densities vanish off the regular locus. The Weyl
coefficient and the change of Haar normalization in the sum over Cartans
are external to this single density.
