# Spherical orbital integrals under rational automorphisms

`SphericalTransportStatement` isolates the invariance argument of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.5, p. 389 after (7.5.3). It allows a further rational conjugation to change the chosen representative of an orbit.

Let $F$ be a nonarchimedean local field of characteristic zero. Let $G$ be connected reductive over $F$ and $M$ an integral model with connected reductive special fibre. Write $K=M(\mathcal O_F)$. Supply a split torus over $\mathcal O_F$ with a closed embedding in $M$ whose generic and special fibres are maximal split tori. Let $a$ be an $F$-automorphism of $G$ such that its action $\alpha$ on rational points preserves $K$ in both directions and fixes the rational points of that generic torus pointwise. Then every complex-valued bi-$K$-invariant function satisfies $f\circ\alpha=f$.

Suppose the full centralizer of $x\in G(F)$ is connected reductive and $y=r\alpha(x)r^{-1}$ with $r\in G(F)$. The full centralizer of $y$ is again connected reductive and the two local signs agree. The assertion `OrbitalChangeOfVariables` uses the canonical topology on rational points. The map $b\mapsto r\alpha(b)r^{-1}$ gives a continuous group isomorphism between the full point centralizers $I,J$. Use Borel structures, a common regular two-sided Haar measure on $G(F)$, regular two-sided Haar measures on $I,J$ transported by this isomorphism, and quotient measures compatible with those choices in the Weil integration formula. Then
$$
\int_{J\backslash G(F)} f(g^{-1}yg)\,d\nu_2(g)
=\int_{I\backslash G(F)} f(g^{-1}xg)\,d\nu_1(g).
$$
These are the total Bochner integrals. This statement compares them without asserting convergence for arbitrary functions. The construction of the automorphism detecting ramification is separate.
