# A multiplicative group action as a dilation

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Chapter 4, p. 56, twists the Cartan and characteristic schemes by the multiplicative group torsor attached to a line bundle. The opening of §4.18, p. 89, uses the compatibility of this construction with the comparison for paired groups.

`Langlands.Ngo.Hitchin.Dilation.ofGm` expresses a left [scheme action](../../GroupScheme/SchemeAction.md) of $\mathbb G_{m,S}$ on $C$ as a [dilation](LineTwist.md). For every test scheme $T$ over $S$ and every unit $r\in\Gamma(T,\mathcal O_T)^\times$, `ofGm_act` evaluates the given action at the point corresponding to $r$ by the inverse of `Gm.pointsEquiv S T`. This uses the same scalar $r$ in both descriptions.

The unit and multiplication laws follow from the group isomorphism on points and the two action laws. Naturality follows by pulling back the point and using `Gm.pointsEquiv_naturality`. Evaluating in both directions of the group isomorphism proves `ofGm_equivariant_iff`, which equates dilation equivariance of a morphism with commutation with the actions on points of every test scheme. This conversion works over an arbitrary scheme without choosing a line bundle.
