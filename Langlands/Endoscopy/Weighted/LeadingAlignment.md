# The leading lift and the two ambient charts

This is the single-field alignment needed before the position expansion of Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, formula (13). Let $H$ be the centralizer of the leading term in $G$, with inclusion $j$, and $M_H$ its Levi in the square `Inherited.LeadingSquare`.

`leadingLift` factors the dual-number point of the ambient leading vector through its own scheme centralizer. It maps back to the original vector. Injectivity of the tangent map and equivariance show that every rational point of $H$ fixes this lift.

Assume the new ambient chart restricts to the chart of $H$. In `orbit_expansion` the original orbit chart and this new chart are compared on toral vectors. The two Levi restrictions preserve toral vectors. Commutativity of the square and its torus identification therefore relate the two expansions by conjugation by the image of the specified geometric point of $M_H$. This gives the presentation of the total vector required in `LeadingOrbit`. The same conjugator fixes the ambient leading vector by the representing property of $H$. Cancelling its adjoint action gives a purely toral presentation of the leading vector in the new chart.

Injectivity of the geometric tangent inclusion recovers this toral presentation for `leadingLift` in $H$. In `Chart.ToralAt.leading` the toral valuation and reduction conditions apply at every position and all root coefficients vanish. Thus the lift always belongs to the lattice and reduces to $(Z,0)$.

`aligned` combines these results with the measure and discriminant identities to produce `Centralized.Aligned`. It assumes the square, the chart restriction and realization, maximality of the original Levi apartment, the stabilizer equality `Matches`, and `LeadingDiscriminantStatement`. `LeadingToralSquare` gives a sufficient condition for `Matches`.
