# Central invariant subspaces of elliptic traces

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.2.2, pp. 444–445, use a decomposition of elliptic distributions by infinitesimal character and the refinement of the stable and unstable spaces by these characters. The stable space supplies the input to elliptic spectral transfer in IV.3.1, pp. 456–457. `EllipticCentralSubspaceStatement` isolates the linear algebra of this refinement for any subspace preserved by the enveloping center.

`EllipticTrace.CentralSubspace` bundles an inner type real reductive group, a twisted space and character, Haar measure and the parabolic, twist and lift data for elliptic traces. It specifies a subspace $W$ of the algebraic trace span and central differential operators $D_z$ in the orbit charts. Assume that the transposes $y\mapsto y\circ D_z$ preserve $W$. This is an invariance assumption and gives no criterion for stability of distributions under stable conjugacy.

For a character $\chi$ of the enveloping center, `part` is the intersection inside $W$ with the span of traces of elliptic realizations having common infinitesimal character $\chi$. These intersections span $W$, and the intersection for $\chi$ consists exactly of those $y\in W$ satisfying
$$
 y\circ D_z = \chi(z)y
$$
for every $z$. The construction allows the group and trace subspace to be chosen independently of the group receiving the spectral transfer.
