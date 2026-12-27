# Realizing the prescribed local double orbits

`DescentOrbitStatement` formulates the last implication in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9 (14), pp. 867–868, in terms of group actions. The preceding factorization is supplied by `DescentPrimitiveStatement` with its explicit cohomological hypotheses.

In `Model` the group `G` acts by twisted conjugation on `E`. The map $\pi$ comes from the adelic simply connected cover. The subgroup `geometric` models points over $\bar F$. The base point is $\eta$, the given fixed adelic point is $d=\eta[d]$, and $z$ models the geometric central correction $z'$. The hypotheses include $\pi(g)\cdot d=z^{-1}\cdot\eta$ and stabilization of $\eta$ by the image of the covering centralizer. Centrality in the group permits a nontrivial twisted action on $\eta$.

For a geometric representative $y$, `Inner` tests the discrepancy between the two actions in (12) after conjugation by $y$. It requires that conjugation by

$$\pi\big(j(x\sigma(x)^{-1})^{-1}u_\sigma\big)\,\sigma(y)y^{-1}$$

on the image of the covering centralizer agree with conjugation by the image of a geometric centralizer element. Here $u_\sigma$ denotes $X(\sigma)u_{E^*}(\sigma)$ as in `DescentPrimitive`.

At each `Place` the local image of $\pi(g)$ is $t r k$. The representative $r$ carries the local point to the base point. The left group $I$ stabilizes the latter, contains the image of the covering centralizer and $r k r^{-1}$, and contains the stabilizer in the torus $T$. The local images of $z$ and the element $t$ lie in $T$. The right group $F$ contains the local images of the fixed points of the cover. These are hypotheses from the local geometric description on pp. 867–868.

The statement puts the local product of $z$ and $t$ in $I$ and produces $g=j(a)\,\mathrm{ambient}(r_0)h$ with $h$ fixed. For $y=z\pi(\mathrm{ambient}(r_0))$ it gives $y^{-1}\cdot\eta=\pi(h)\cdot d$ and membership in `Model.fibre`. This set imposes geometricity of the representative, Galois invariance of its conjugate of $\eta$, the inner comparison and membership in $I r F$ at every place. Interpretation of this set as representatives of the number-field descent classes, including the unramified interpretation of the prescribed orbits, requires the geometric identifications.
