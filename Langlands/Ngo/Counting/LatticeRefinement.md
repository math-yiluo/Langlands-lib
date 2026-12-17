# Finite-index refinement of a represented quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 139, observes
after Hypothesis 8.1.9 that its third condition persists for a
Frobenius-stable subgroup of finite index. `LatticeRefinementStatement`
states the geometric comparison for the acted-on scheme that underlies
this observation and the transition in Proposition 8.1.13, p. 140.
This file states the result without proving it.

Let a locally finite type commutative group scheme $G$ act on a locally
finite type scheme $X$ over a finite field $k$, with quasi-compact
geometric stabilizers. Let $L',L$ be discrete torsion-free subgroups of
$G$ over $k$, with $L'(\bar k)$ a finite-index subgroup of $L(\bar k)$.
Suppose $\pi:X\to Y$ represents the fppf quotient by $L$. Then the
quotient by $L'$ is representable. For every representative
$\pi':X\to Y'$ there is a unique $r:Y'\to Y$ with $r\pi'=\pi$.
It is finite, étale and surjective. If $Y$ is quasi-compact, locally of
finite type or separated over $k$, then $Y'$ has the corresponding
property. In particular finite type passes to $Y'$.

The reason is that freeness identifies $X$ locally over $Y$ with the
trivial $L$-torsor. The quotient by $L'$ on such a trivialization is the
product with the finite étale scheme associated to the Galois set
$L(\bar k)/L'(\bar k)$. Finite étale schemes admit effective descent,
and the sheaf quotient fixes the comparison map uniquely. The latter
uniqueness gives compatibility of the comparisons under composition.
