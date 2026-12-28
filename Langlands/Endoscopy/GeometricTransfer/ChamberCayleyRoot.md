# A Cayley wall from a simple tangent direction

The chamber comparison in Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3),
pp. 122–123, motivates this construction for ordinary connected real groups.
It uses the geometry of the Cayley transform from `CayleyTransformCartan`
and constructs the whole ray needed by `ChamberCayleyRay`.

`RootRay` specifies a theta-stable Cartan $H$, a positive system $P$, a
point $x$ of the rho cover, and a direction $X$ in the Lie algebra of the
Cartan in the zero group. A noncompact imaginary root $\alpha$ satisfies
$\xi_\alpha(x)=1$ and $\alpha(X)=0$. Every $\beta\in P$ distinct from
$\pm\alpha$ with $\xi_\beta(x)=1$ satisfies $\beta(X)\ne0$.

`RootRay.exists_wall` constructs a wall with original path $x\exp(tX)$
and a transformed exponential ray, retaining the prescribed Iwasawa
coordinates, Haar measures and compatible quotient measure on the source
side. The transformed Cartan has split rank one higher.

## Construction

The exponential formula for root characters keeps the original path on
the wall of $\alpha$. In the small ball of `InvariantIntegralWallChart`,
the character of a positive root equals one precisely when it equals one
at the center and the root kills the displacement. Transversality thus
excludes every other wall for small positive $t$.

Choose a normalized noncompact root plane, perform its Cayley transform,
and choose a positive system and compatible measures on the new Cartan.
The original base point projects into the new Cartan subgroup. Lift that
projection to the new rho cover using surjectivity. The Cayley projection
subtracts the normal component, which vanishes on $X$, so the two tangent
vectors coincide in the ambient algebra. Exponentiating therefore gives
the same point of the zero group along both paths. The absence of any
other original wall implies imaginary regularity of the transformed points
by `cartanRootCharacter_cayleyCartan_ne_one`. These paths and root plane
data give the wall and the condition `Wall.OnRay`.
