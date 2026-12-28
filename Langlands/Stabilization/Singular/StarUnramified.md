# Splitting over the maximal unramified extension and the star action

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Proposition 7.5, pp. 387–388, uses nontrivial inertia on the based endoscopic datum when the quasi-split group is ramified. `StarUnramifiedStatement` makes the group-theoretic criterion for this step explicit.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology. Let $H$ be quasi-split over $F$, equipped with Galois pinning data over $\bar F$ as in `DiagramPinned`. The chosen maximal torus is defined over $F$. Its chosen geometric chamber need not be rational. For **every** $F$-isomorphism $\phi:F^{\mathrm{sep}}\simeq\bar F$ the following conditions are equivalent.

* $H$ is unramified in the sense of `Conventions.groupUnramified`. It is quasi-split and has a split maximal torus after base change to the fixed field of inertia in $F^{\mathrm{sep}}$.
* For every $\tau$ in the inertia subgroup of $\operatorname{Gal}(F^{\mathrm{sep}}/F)$, the star action of $\phi\tau\phi^{-1}$ on the based root datum of $H$ is trivial.

The star action corrects the ordinary Galois action by a Weyl element to preserve the chosen base. This distinction allows the criterion to be used with a torus matching the centralizer of a semisimple point.
