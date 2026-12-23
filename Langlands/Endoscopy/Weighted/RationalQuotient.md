# Twisted rationality on the Levi quotient

Let $F$ be the local field, $k$ a coefficient field in $F$, and $\pi$ the
chosen unramified quotient with group $\Gamma$. Use a Levi chart for $P$ in
an ambient datum $D$. `MatchesAction` allows the actions $\rho$ on $D$ and $\delta$ on $P$
to differ by a Levi Weyl element at each
$\gamma\in\Gamma$. The condition on characters is

$$
\delta(\gamma)C(\chi)=C(w_\gamma\rho(\gamma)\chi).
$$

There is no need to choose the $w_\gamma$ multiplicatively.
`RationalQuotient` is the equation
$a(\delta(\pi(\tau))f)=\tau(a(f))$ for every Galois element $\tau$ and
invariant function $f$. Here the action on functions is `Ngo.invariantTransport`.

In `point_change` the extra Weyl factor disappears by equality of quotient
points on an orbit. For the adjusted action, evaluating a transported
character at the changed toral vector cancels the character action, leaving
just the Galois action on its value. This proves the identity on the
polynomial algebra by generation and hence on the invariants.

A rational regular parameter therefore gives a rational quotient point.
Conversely, on a regular Levi fibre under the hypotheses of `orbit_eq`,
apply the identity to the inverse transport of each invariant function.
Every changed vector then belongs to the same fibre, hence the same Levi
orbit. For an ambient regular lift the discriminant condition follows
from the product formula. `LeviQuotientChart.parameter` packages its orbit
and this fixedness proof as a `RegularParameter`.
