# Integral subgroups and the spherical unit

This is a construction of the unit function used in the change of
places in J. Arthur, *A stable trace formula I. General expansions*,
§§1–2, pp. 13–14 and 30–34. Let $V$ contain all infinite places and let
$W$ be a finite set disjoint from $V$. Assume that the local characters
are trivial on bounded elements outside $V$.

On each tuple $j$ of local components let $U_j$ be the product of the
distinguished integral subgroups. The function `IntegralUnit.value` on
this component is zero off $Z_W U_j$. For $zx\in U_j$ its value at $x$
is $\zeta_W(z)$. Thus translation by $t\in Z_W$ acts on values by
$\zeta_W(t)^{-1}$.

The main well-definedness point is `trivial`. Lift $j$ to a global
component. At each place use the closed embedding of the torus in that
component to pull the compact subgroup back to a compact subgroup of
the torus. The localization identity in `centralHeight` identifies the
torus coordinate in this pullback. Triviality on bounded elements now
applies at each place. For two choices $z,z'$ with $zx,z'x\in U_j$,
the element $z'z^{-1}$ maps into $U_j$, so both choices give the same
value. This also proves the central translation law.

Right invariance under $U_j$ gives local constancy since $U_j$ is open.
The nonzero set is therefore closed. The compact sets $U_j$ in the
finitely many components cover its image modulo the center. Finally
`spherical` transports the integral subgroups to the coordinates used
by the original families, assuming their levels agree there. Taking
$z=1$ proves normalization on those subgroups. Membership in a
specified subspace of added-place tests requires a further hypothesis
on that space.
