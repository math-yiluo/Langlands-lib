# From the norm torus to central translation and descent

`normCentre` proves `NormCentreStatement`. The input torus square follows
from `CarriesDiagram` by taking the transported torus coordinate and
substituting the commutative square in the target inclusion. The formulas
for moving the two origins are unnecessary here.

Apply `RootCentre.restriction_unique` to the chart map. For $z$ central,
choose its lift $t$ with `RootCentre.lift_unique`. In `twist_lift`, the
pinning square and `OriginChange.mapRat` identify the image of the twisted
coordinate $a(t)$ with $e\alpha(z)e^{-1}$. The latter equals $\alpha(z)$ by
centrality. The kernel equation kills $t a(t)^{-1}$, so the two lifts have
the same image under the chart map. This gives `invariant`.

For `equivariant`, the first conjugacy equation in `CarriesTori` gives a
lift of $g(z)$ since conjugation fixes $g(z)$. Substitute that lift in the
second equation. Its image is central by the restriction formula, so the
second conjugation also disappears. Taking $g,h$ to be the coefficient
actions gives the equivariance used in `endoscopicSpace`.

For `forward`, multiply the matching coordinate on the left by the lift
of $z$. Multiplicativity gives the two central factors, which pass through
twisted conjugation. Applying this implication to $z^{-1}$ proves the
converse in `translates`. Finally the restriction formula alone already
forces uniqueness of the homomorphism by `restriction_unique`.
