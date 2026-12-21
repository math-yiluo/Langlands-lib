# The component factor for the global twists

`Langlands.Stabilization.Global.KappaOrdersStatement` gives four calculations of the group `Coefficient.kappaG L` and its component order in the matrix model. In the notation of [Geometry](../Coefficient/Geometry.md), set

$$ U=Z(\widehat{G^0})^W,\qquad \kappa_G=(U^0)^{\widehat\theta}. $$

The topology is the complex matrix topology. The component order is the index of the identity component of $\kappa_G$ in $\kappa_G$. This is the factor whose **reciprocal** appears in Arthur, *The Endoscopic Classification of Representations*, §3.2, (3.2.4)–(3.2.6), pp. 135–137, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, (4.2.4)–(4.2.7), pp. 89–90.

## Hypotheses in matrix coordinates

For a group $W$ and `TwistedMatrixLGroup W` called $L$, let $e:D\simeq L.\mathrm{dual}$ be a group isomorphism from the indicated complex group. `HasLifts` says that each $w\in W$ admits a lift in $L$ inducing the prescribed action on $D$ in these coordinates. Any two lifts differ by the dual group, so their conjugations agree on its centre. This is why a single lift per element suffices to compute `fixedG L`, which tests commutation with **all** lifts. `HasTwist` prescribes the action by conjugation of the separate matrix `L.twist` on $D$.

Write $a(g)=\widetilde J\,{}^tg^{-1}\widetilde J^{-1}$ for `UnitaryExtension.theta N`, the pinned inverse transpose with the signed antidiagonal of Arthur (1.2.1), p. 9, and Mok (2.1.1), p. 6. In each occurrence of $\mathrm{GL}_N$ assume $N>0$. In the quadratic cases $H\subset W$ has index two and models the subgroup for the quadratic field.

| Conjunct | $D$ and action of $W$ | Action required of the twist | Conclusion |
|---|---|---|---|
| `SplitGLKappa` | $\mathrm{GL}_N(\mathbb C)$ with trivial action | $a$ | $\#\kappa_G=\#\pi_0(\kappa_G)=2$ |
| `QuadraticGLKappa` | $\mathrm{GL}_N(\mathbb C)^2$ with interchange outside $H$, trivial on $H$ | $(x,y)\mapsto(a(y),a(x))$ | $\#\kappa_G=\#\pi_0(\kappa_G)=2$ |
| `EvenOrthogonalKappa` | $\mathrm{SO}_{2m+2}(\mathbb C)$ with the middle swap through a sign character $\eta$ | arbitrary | $\kappa_G=1$, $\#\pi_0(\kappa_G)=1$ |
| `UnitaryKappa` | $\mathrm{GL}_N(\mathbb C)$ with action $a$ outside $H$, trivial on $H$ | arbitrary | $\kappa_G=1$, $\#\pi_0(\kappa_G)=1$ |

## Origin of the calculation

In the first two rows $e$ is required to be continuous. In the split case the scalar torus is connected. For restriction of scalars the interchange gives the diagonal scalar torus, again connected. The second twist is Mok (2.1.2), p. 8. Both twists act on the respective torus by inversion, giving the two scalar signs. The assertions use the actual subgroup and its topology directly, independently of the determinant substitution in (3.2.5).

In the even orthogonal case $m\geq0$ and $\eta$ is required to be nontrivial if $m=0$, as in Arthur §1.2, pp. 10–12. The order for the supplementary triplet of p. 136 is derived by using the finite fixed centre $\{\pm I\}$ before imposing the outer twist. Likewise for the unitary dual the nonidentity coset already acts by inversion on the centre. A finite subgroup of a complex matrix group has trivial identity component, so both assertions work for every twist of the matrix model and need no continuity hypothesis on $e$. This includes the ordinary unitary case of Mok p. 89.
