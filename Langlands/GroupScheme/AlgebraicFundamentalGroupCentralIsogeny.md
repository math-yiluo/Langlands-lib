# Central isogenies induce injections on algebraic fundamental groups

`Langlands.GroupScheme.AlgebraicFundamentalGroup.fundamentalGroupMap_injective_of_isCentralIsogeny`
proves that a central isogeny $p:H\to G$ of connected reductive groups over a field
$k$ induces an injection $\pi_1(H)\to\pi_1(G)$, computed over a separable closure
$E/k$. The characteristic is arbitrary.

This is a consequence of the cocharacter presentation in
[`AlgebraicFundamentalGroup`](AlgebraicFundamentalGroup.md) and the comparison of
covers in [`AlgebraicFundamentalGroupCentralTorusGeometry`](AlgebraicFundamentalGroupCentralTorusGeometry.md).
The cover comparison uses the full central kernel of the quotient map. It applies
to the commutative group scheme $\ker p$ even when that kernel is not smooth.

## Proof

Let $T$ be the chosen maximal torus of $H$. `Choice.exists_torusFactorization`
gives a maximal torus $T'$ of $G$ and a map $e:T\to T'$ restricting $p$.
By `isFinite_torusRestriction`, $e$ is finite. Finiteness persists after base change
to $E$, so `cocharacterMapInt_injective_of_isFinite` gives injectivity of $e_*$ on
cocharacters.

The central isogeny is an fppf quotient by its scheme-theoretic kernel.
`CentralTorus.exists_coverIso` identifies the simply connected covers of the
derived groups compatibly with $p$. By `CentralTorus.exists_scTorusIso` this
identification restricts to an isomorphism $\varphi:T_{\rm sc}\to T'_{\rm sc}$
of the preimage tori. Writing $r,r'$ for the projections to $T,T'$, we have
$e\circ r=r'\circ\varphi$.

Take a kernel class represented by $\nu\in X_*(T)$. By
`algebraicFundamentalGroupMap` its image is the class of $e_*\nu$ transported
from the presentation at $T'$ to the chosen one for $G$. The comparison is
injective by `algebraicFundamentalGroupComparison`, so $e_*\nu=r'_*t$ for some
$t\in X_*(T'_{\rm sc})$. Write $t=\varphi_*s$ using `cocharacterLattice.congr`.
Then $e_*\nu=e_*r_*s$, hence $\nu=r_*s$ by injectivity. Its class vanishes.
