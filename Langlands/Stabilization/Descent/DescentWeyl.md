# The Weyl and based factors of the descent action

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed p. 840, (1), and p. 843, (5) and its consequence for the
stable parameter. The receiving type is `StableParameters.Pair`, before passage
to stable classes as in VII.1.1.

Work on the integral root datum of the common pinned endoscopic group, after
identifying the two root systems in the comparison. The full action $\delta$
represents the common product

$$\omega_{\bar H}(\sigma)\omega_{\bar G}(\sigma)\sigma_{G^*}
=\omega_{\bar G'}(\sigma)\omega_{G'}(\sigma)\sigma_{G^*}.$$

Here the based factor is the **whole** automorphism
$\omega_{G'}(\sigma)\sigma_{G^*}$. `DescentWeylAction` identifies the Weyl
group in the stable coordinates with the Weyl subgroup of the pinned root datum.
Its Galois action is conjugation by the based projection. For each $\sigma$
the transport of torus parameters respects multiplication on the left by a
Weyl element and gives the base action at the based projection. Dependence on
$\sigma$ allows for the action on the central torsor.

`DescentWeylStatement` starts with a locally constant full action fixing the
chosen $\mu$ in this transport. It gives a stable pair with that coordinate
whose Weyl factor times the based projection is $\delta$. Both factors are
unique even among arbitrary pointwise decompositions in the two subgroups.
The Weyl factor is trivial exactly where the full action preserves the base,
in particular wherever the full action is trivial.

The statement assumes the common root datum, action and compatibility of
coordinates. It handles the factorization in (1) and the stable-pair step
following (5). The diagram that identifies the root systems, the geometric
construction of the full action and the ellipticity and relevance arguments
are separate.
