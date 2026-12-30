# Projecting a chart bound onto a cocharacter weight

Fix a cocharacter $\nu$ in the chart apartment and let $w$ describe the weights it gives to the chart roots. The lemmas here combine the support calculation of `FacetGeometricWeights` with the diagonal projection identity of `FacetProjectionProof`.

`InApartment.weightPart_coords` determines the geometric projector $\pi_m$ on the scalar extension of a rational Lie vector. It keeps the toral coordinates precisely for $m=0$ and the coordinate of a root $a$ precisely for $w(a)=m$, setting the other coordinates to zero. The proof uses induction over the supremum of the rational cocharacter weight spaces. On a single weight space the projector is either the identity or zero, and `InApartment.weight_support` excludes every incompatible coordinate. Linearity gives the addition step. As a consequence `InApartment.splitBound_weightPart_ext` preserves each split bound, since a zero coordinate satisfies every bound.

For a point $u$ in the dynamic unipotent subgroup of $\nu$, base change to the separable closure gives

$$\pi_m\operatorname{Ad}(u)\pi_m=\pi_m.$$

If $X$ is a rational vector of weight $m$, its extension is fixed by $\pi_m$. Projecting the extension of $u\cdot X$ therefore recovers the extension of $X$. This proves `InApartment.splitBound_of_unipotent_smul` at the same position and depth as the given bound on $u\cdot X$.
