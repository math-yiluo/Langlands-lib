# Ellipticity from the joint fixed cocharacters of a dual torus

For the endoscopic datum of Mœglin–Waldspurger I.1.5, this module gives a sufficient condition for `Data.EndoscopicDatum.IsElliptic`. The application to angular changes is motivated by the elliptic rows of I.4.11(ii), pp. 95–96.

MW I.1.14, p. 24, expresses ellipticity as equality of the connected Weil-fixed endoscopic center and the connected Weil-and-twist-fixed ambient center. The Lean predicate uses the inclusion of the first group in the ambient center. To see the relation, an element of the first group lying in the ambient center commutes with the twisted element and with lifts of all Weil elements, hence is fixed by both actions. Connectedness puts this group in the indicated identity component. Conversely the jointly fixed ambient center's identity component lies in the neutral centralizer defining the endoscopic dual group and commutes with the extension. The Lean conclusion here is the inclusion.

For a normalizing section $U$, write $M$ for the cocharacters of the ambient dual torus, $\theta$ for the action of the twisted element and $\tau$ for the action of the Weil generator. `TorusChart` asks for injectivity of the torus parametrization, continuous recovery of each character on its image and the following centralizer condition. An ambient dual element commuting with all the angular points of the $\theta$-fixed cocharacters belongs to the torus.

Suppose the two actions commute, $\theta^n=1$ with $n>0$, and $p:M\to N$ is a homomorphism whose dual torus map has kernel mapping into the ambient center. Suppose $p$ kills the cocharacters fixed by both actions. Then `NormalizingSection.elliptic` proves ellipticity.

* For each twist-fixed cocharacter, the angular points lie in the connected centralizer of the twisted element. Indeed, they form a continuous image of $\mathbf C^\times$ containing the identity. Thus they belong to the endoscopic dual group.
* An element of that dual group centralizing the endoscopic extension consequently lies in the ambient torus. Its torus coordinates are fixed by both actions, by commutation with the twisted element and with the section at $j$.
* In additive notation the orbit sum $\sum_{i=0}^{n-1}\theta^i m$ is twist-fixed by telescoping. Applying $1+\tau$ gives a joint fixed cocharacter. Evaluating a character trivial on these cocharacters at a joint fixed point gives a $2n$-th root of unity by `Characters.fixed_torsion`.
* In particular every character pulled back through $p$ takes values in a finite set on the fixed center. By continuity it is constant on the identity component, hence equal to one there. The kernel hypothesis gives the required inclusion in the ambient center.

`NormalizingSection.varied_elliptic` uses the same torus, actions and chart for all the angular changes of `KChangedDatum`, taking $p$ to be the covering lattice map. Equivariance of the difference map implies commutation of the two actions. The chart and lattice hypotheses remain explicit.
