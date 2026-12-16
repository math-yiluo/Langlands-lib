# The marked arithmetic twist at the two translated away levels

`MarkedTuple.levelIso` lifts `twistIso` to levels. Given two away levels on the
marked tuple, suppose its rational Frobenius carries the first orbit to the
second orbit at `traitAwayPoint`. Then the twist identifies the Frobenius
pullback of the first level with the second level. The underlying tuple
isomorphism is definitionally `twistIso`.

This construction adapts `HarrisKottwitzTraitFrobeniusLevel` to a tuple before
the choice of a fixed point. Relative Frobenius acts on the orbit by pullback.
Indeed, transport along the residue Frobenius isomorphism of geometric points
agrees with restriction along the map used for relative Frobenius, since both
maps of test objects have the same underlying scheme morphism. Functoriality
on rational Tate modules and `MarkedTuple.frobenius_eq` give the orbit equation
for the arithmetic twist. `levelIsoOfOrbitAt` extends this equation to every
geometric point by transport.

For an away comparison and an away coordinate satisfying `HeckeFixedAt`,
`MarkedTuple.exists_levelIso` first applies `markedAwayLevel` using the rational
marking and its polarization equation. It then applies `levelIso` to the two
translated levels, in the order right then left. The result retains both the
underlying twist and the source orbit transported by the marking. The latter
is the orbit of the comparison composed with right multiplication by the inverse
of the specified coordinate.
