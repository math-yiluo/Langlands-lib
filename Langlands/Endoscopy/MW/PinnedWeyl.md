# A reflection criterion for Weyl compatibility

Mœglin and Waldspurger, vol. 1, I.1.5, p. 9, identify the endoscopic
Weyl group with a subgroup of the fixed Weyl group on the source side.
`PinnedWeylStatement` gives the passage from the corresponding reflection
calculation on lattices to the normalizer condition on geometric points
in `SimultaneousTransfer.NormChart.WeylCompatibility`.

Use affine groups with split pinnings $P,Q$ over an algebraically closed
field of characteristic zero. Let $a$ be an automorphism of the source
pinning. A Weyl element whose permutation of the roots commutes with that
of $a$ admits a representative in the normalizer of the source torus that
is fixed by $a$ and induces the specified action on all characters.

For a map $f$ from the target character lattice to the source character
lattice, `PinnedWeyl.LiftsReflections` says that for each target root $j$
there is such a Weyl element $v$ satisfying $v f=f s_j$, where $s_j$ is
the corresponding reflection. The conclusion `PinnedWeyl.LiftsWeyl` gives
an actual fixed normalizer representative intertwining the actions for
each element of the target Weyl group. The representatives need not form
a homomorphism.

In a geometric norm chart take $f$ to be pullback by its torus morphism.
The reflection hypothesis then implies the simultaneous conjugation
condition of Weyl compatibility, including stabilization of the source
origin. The statement isolates the lifting step and assumes the reflection
calculation for the particular pair of root data.
