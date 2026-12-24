# The common real L-group and twisted L-space

In *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11 p. 16,
Mœglin and Waldspurger identify the $L$-groups and twisted $L$-spaces of the
components of a real K-space. `KDualStatement` gives this identification
in the [semidirect product coordinates](DualTwist.md) and checks its effect
on the conjugation equation in I.1.5 p. 9.

For any two pinned components, `KSpace.DualLift` consists of an actual
[pinned complex dual comparison](DualComparison.md) inducing the prescribed
map of the dual torus and an isomorphism of the Weil semidirect products
acting on the first factor by this pinned comparison and fixing the second.
It exists uniquely and these comparisons compose through any third pinned
component. The group scheme comparison intertwines the two dual twists.
On the $L$-groups, for any extensions of the twists that fix the Weil
sections, the isomorphism also intertwines the extensions. This identifies
their twisted spaces in left coordinates.

For each continuous representative $a$ of a central Weil class there is
a representative $b$ related to it by the coweight formula of
[KTriplet](KTriplet.md). The comparison intertwines the corresponding
central shifts. If $A$ denotes the extension of the twist and $s$ is a
complex dual point, `dualAd` is conjugation by $s\widehat\theta$ in these
coordinates. The assertion identifies the equations
$$
\operatorname{Ad}(s\widehat\theta)(x)=a(w)x,\qquad w=\operatorname{pr}_W(x)
$$
before and after transport for all $s$ and $x$. This comparison concerns
the equation on individual elements. It makes no assertion about which
subgroups satisfy the other conditions for endoscopic data.
