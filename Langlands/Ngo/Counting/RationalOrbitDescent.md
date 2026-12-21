# The rational orbit inside a translated geometric Springer locus

Let $F\subset E$ be an extension of valued fields with valuation rings $R\subset A$, and suppose $\tau\in\operatorname{Aut}_F(E)$ preserves $A$ in both directions and has fixed field $F$. Let $N$ be an integral model of $G/F$ acting on a separated $R$-scheme $V$. Write $i:G(F)\to G(E)$ for extension, $\rho$ for the induced coefficient automorphism of $G(E)$ and $K=N(R)$ for the subgroup of integral points in $G(F)$. The section $x$ of $V$ gives $x_E$ by evaluation.

`RationalOrbitDescentStatement` asserts `RationalOrbitComparison` for these valuation rings. Suppose $z,g\in G(E)$ satisfy $z\cdot x_E=x_E$ and $z\rho(g)=g$. Then $g^{-1}\cdot x_E$ is the extension of a unique $y\in V(F)$. For every $h\in G(F)$,

* $h$ fixes $y$ exactly when $g i(h) g^{-1}$ fixes $x_E$.
* `modelOrbitTest` at $g i(h)$ holds exactly when $h^{-1}\cdot y$ lies in the image of $V(R)\to V(F)$. The test asks for extension across $\operatorname{Spec} A$ of the translate by the projected inverse group element on $\operatorname{Spec} E$.

In particular the translated geometric test and the rational unit test give equal subsets of $G(F)/K$, using representatives $h$ for right multiplication by $K$.

This isolates the change from a trivialization of a twist to a rational integral orbit in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2, pp. 145–146. In `RationalKernelOrbits` the element $z$ here is the image in $G(E)$ of the torus element defining the twist. `PeriodicCosets` supplies the two field conditions for the transported geometric Frobenius on a completed unramified extension. The comparison follows from fixed coefficient descent on the field and integer rings, the intersection of the integer rings with the smaller field, and the compatibility of the action in `ModelPointAction`. Identifying the stabilizer with a particular torus requires additional information on the original action.
