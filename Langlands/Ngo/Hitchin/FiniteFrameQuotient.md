# A finite subgroup of rational frame changes

Let $M$ be a smooth affine commutative group over an algebraically closed
field $k$, and let $A$ be a finite subgroup of $M(k)$. This construction is
motivated by the rigidification in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.5.6 and Proposition 4.5.7, pp. 62–63. In that setting a rational
change of frame may come from an automorphism of the trivial torsor. Here
$A$ is arbitrary and the quotient is a general group scheme construction.

`Framing.finiteInclusion` maps the constant group on $A$ into $M$ by the
specified point on each summand. Multiplicativity can be checked where both
labels are constant. `cover_finiteInclusion` records that the open cover by
the fibres of any label function gives a covering sieve for the fppf topology.
These arguments use the [description of sections of finite constant groups](../../GroupScheme/ConstantFiniteSections.md).

For `finiteInclusion_closed`, equality of the images of two maps from an
arbitrary test forces their labels at each point to agree, since rational
points are determined by their underlying points. This proves monicity.
The map is finite since the source is finite and the target separated over
$k$, so it is a closed immersion.

`finiteQuotient` applies `affineNormalSubgroupQuotient` to this closed
subgroup, normal by commutativity. It gives an affine group $Q$ and a flat,
surjective, locally finitely presented homomorphism $M\to Q$ whose kernel
functor is the image of the constant subgroup. Smoothness of $Q$ follows
from `RelativeRoot.IsFppfQuotient.smooth_target`.
