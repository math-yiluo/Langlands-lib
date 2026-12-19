# Integral consequences of the pinned trivialization

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2, p. 122,
chooses an origin $o=\dot\delta$ in the twisted unit and an integral
correction $t=\dot t$ over an unramified extension. The pinned automorphism
$\tau$ and the action $\beta$ of the origin satisfy
$\tau_E=\operatorname{Int}(t)\circ\beta_E$. This is the relation used in
§4.2 to pass to a semidirect product.

`PinnedModelData` records the part of that setup needed here. It works
over any extension $E/F$ of valued fields with extending valuation. The
unit subgroup is the image of the integral points of a model $M$. The
origin acts by an algebraic automorphism $\beta$ over $F$. A second
algebraic automorphism $\tau$ over $F$ extends to a model isomorphism,
$t$ lies in the integral subgroup of the base-changed model, and the
displayed relation holds as an equality of isomorphisms. This formulation
uses the relation and integrality directly, without needing the root
vectors of the pinning.

`chartAutomorphism` at $\xi$ composes $\beta$ with conjugation by the
coordinate of $\xi$ relative to $o$. The statement asserts that this
automorphism induces the given twisted action on rational points and
extends to an automorphism of $M$ whenever $\xi$ is in the twisted unit.
It also asserts that $\sigma(t)t^{-1}$ is central for every $F$-automorphism
$\sigma$ of $E$.

If the chosen component $\theta$ acts on $G_E(E)$ via $\tau_E$, then
`HasChartSubgroup` holds for the unit subgroup. For positive $a,b$ prime
to $p$ with $\theta^a=1$ and $(\sigma(t)t^{-1})^b=1$ for every $\sigma$,
the full `IsPinnedChart` conditions follow. The two prime-to-$p$ bounds
are explicit additional inputs to this last assertion.
