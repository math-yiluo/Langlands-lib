# Central classes in nonabelian first cohomology

`Langlands.Stabilization.Descent.DescentCentralImageStatement` is the
central cohomology calculation of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VII.7.5(5), pp. 878–879, also used
locally on p. 881. It applies to any equivariant homomorphism $j:Z\to I$
from a commutative group into the centre of a group with $\Gamma$-action.
In VII.7.5 this is the inclusion of $Z(I^\star)$ in $I^\star$ on geometric
points and $\Gamma$ is the absolute Galois group.

Take first cohomology represented by locally constant cocycles, using
`Endoscopy.StableOrbit.LocallyConstantH1`. For the induced pointed map
$c:H^1(\Gamma,Z)\to H^1(\Gamma,I)$, two classes $x,y$ have the same
image exactly when $c(yx^{-1})$ is neutral. Indeed the change of cochain
between central cocycles can be moved past the first cocycle, leaving
a coboundary. Consequently the inverse image $N$ of the neutral class is
a subgroup. The quotient by $N$ embeds in $H^1(\Gamma,I)$ by the map
induced by $c$, with image precisely the central classes coming from $Z$.
This describes the group on that image without requiring a group law on
nonabelian first cohomology.
