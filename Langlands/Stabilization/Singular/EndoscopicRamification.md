# Ramification of a quasi-split group at a matching torus

In the proof of Proposition 7.5 of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), pp. 387–389, the action of inertia on the endoscopic group supplies the obstruction used for vanishing. `EndoscopicRamificationStatement` translates this part of the argument into a test on cocharacters.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology. Let $M,H$ be groups with Galois pinning data over the algebraic closure $L$ of $F$ as in `DiagramPinned`, with $H$ quasi-split. Let $T$ be a commutative group scheme over $F$ equipped with `LieGeometricCoordinates` $A$ for $M$. This includes an identification $a:Y_M\simeq X_*(T_L)$ and a Weyl comparison for each Galois element. Let $s:X_*(T_L)\to\mathbb C^\times$ be Galois invariant.

`HasEndoscopicTorusMatch` requires an $F$-isomorphism $j:T_H\simeq T$ from the torus of the pinning of $H$ and an isomorphism of root data from the subsystem of $M$ defined by $s(a(\alpha^\vee))=1$ to the root datum of $H$. The subsystem retains both full lattices. The contravariant cocharacter map of the isomorphism, followed by $a$, must be postcomposition by $j_L$. No chamber compatibility is required.

Given this match, for each $\sigma\in\operatorname{Gal}(L/F)$ its star action on $H$ is trivial exactly when some element $w$ in the reflection group of this subsystem satisfies
$$
 a(w^*y)=\sigma^{-1}a(y)\qquad(y\in Y_M).
$$
Here $w^*$ denotes the contravariant cocharacter map. Consequently `HasAbsoluteRamification A s`, the failure of this equation for an inertia element transported from the separable closure, is equivalent to failure of `Conventions.groupUnramified` for $H$. The statement assumes a torus match. It does not construct one from an endoscopic triple.
