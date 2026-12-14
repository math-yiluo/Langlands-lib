# Common wall coordinates for the two real Cartan subalgebras

Let $Z=\ker\operatorname{Re}\alpha$ for a normalized real root triple
$(E,F,H)$ in a theta-stable Cartan setting. The two linear isomorphisms
`splitWallChart` and `compactWallChart` send $(z,t)$ to $z+tH$ and
$z+t(E-F)$ in the original Cartan and its inverse Cayley transform,
respectively.

The split coordinate $t$ is recovered by applying $\operatorname{Re}\alpha/2$.
Subtracting $tH$ gives a vector in $Z$. In the transformed Cartan, the
description of its elements in [RealCartanInverseCayley](RealCartanInverseCayley.md)
gives surjectivity. For injectivity, the transformed root takes the value
$2it$ by [RealCartanInverseCayleyRoot](RealCartanInverseCayleyRoot.md), so a
zero image forces first $t=0$ and then $z=0$.

If $b$ lies on the rank-one wall, it fixes $E$ and $F$ under the adjoint
action by [RealCartanRankOneCoordinates](RealCartanRankOneCoordinates.md).
It already fixes $Z$, so `compactWallPoint` realizes $b$ in the transformed
Cartan subgroup.
