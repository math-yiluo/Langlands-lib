# Quasi-split groups with a prescribed matrix L-group

Let $F$ be a number field with absolute Galois group $\Gamma=\mathrm{Gal}(\bar F/F)$, and let $L$ be a `MatrixLGroup` over $\Gamma$. It is a subgroup of $\mathrm{GL}_n(\mathbb C)\times\Gamma$ whose dual group $\widehat H$ (the matrices $g$ with $(g,1)\in L$) is connected. `QuasiSplitRealizationStatement` assumes the conditions that [`DualModel`](DualModel.md) imposes on its L-group:

* $L$ is closed in $\mathrm{GL}_n(\mathbb C)\times\Gamma$;
* there is a continuous homomorphism $s:\Gamma\to\mathrm{GL}_n(\mathbb C)$ with $(s(\sigma),\sigma)\in L$ for all $\sigma$;
* $\widehat H$ is Zariski closed (`MatrixLGroup.Algebraic`);
* every normal subgroup of $\widehat H$ consisting of unipotent matrices is trivial.

It asserts that some quasi-split group scheme $H$ over $\operatorname{Spec}F$ (`IsQuasiSplit`) admits a `DualModel F H L`, that is, a realization of $L$ as the L-group of $H$ on maximal tori.

## Mathematical origin

Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§7.2–7.6, pp. 630–631, attaches to an endoscopic datum $(s,\rho)$ the group $\widehat H$ with the Galois action defined by $\rho$. He asserts that every endoscopic datum arises from an endoscopic triple $(H,s,\eta)$ with $H$ quasi-split over $F$. This statement isolates the group-theoretic step, for matrix L-groups of the kind used by `DualModel`.

The intended construction is as follows. The hypotheses make $\widehat H$ a connected reductive complex group, as in `DiagonalCartanExistenceStatement` (module `Langlands.Stabilization.Coefficient.DiagonalCartanExistence`). Conjugation by $s(\sigma)$ gives an action of $\Gamma$ on $\widehat H$, and its image in the outer automorphism group defines a continuous action of $\Gamma$ on the based root datum of $\widehat H$. Dualizing gives a based root datum with $\Gamma$-action. Conrad, *Reductive group schemes* (2014), §7.2, pp. 256–259, twists the pinned split group with this based root datum by the action, through the section of $\mathrm{Aut}\to\mathrm{Out}$ given by the pinning. The result is a quasi-split group over $F$ with the prescribed Galois action on its based root datum, unique up to isomorphism (Proposition 7.2.12). `DualModel` constrains only the outer Galois action on dual tori, so this group carries a dual model in $L$.

The module states the theorem and does not prove it.
