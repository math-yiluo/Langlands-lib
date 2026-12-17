# Weighted linearization in arbitrary outer frames

`Langlands.Ngo.toralTwistLinearization` proves
`Langlands.Ngo.ToralTwistLinearizationStatement`. The construction formalizes
the passage from homogeneous coordinates on the split quotient to the
twisted quotient in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), [§§1.2–1.3, pp. 10–11](https://doi.org/10.1007/s10240-010-0026-7).

The proof applies `toralTwistLinearization_of_split` from
`Langlands.Ngo.ToralTwist.Assemble` to `chevalleyRestriction` and
`kostantCoordinates`. The first theorem supplies the restriction isomorphism
used to define the characteristic map. The second gives split homogeneous
coordinates for that same map. `Langlands.Ngo.KostantCharts` organizes the
coordinates of each weight into a representation of the outer group.

For each weight, descent along the associated scheme of linear frames
produces a locally free module sheaf of the specified rank. In an outer
frame its sections are columns of functions. The changes of frame agree
with the transformations of the split coordinates, so these identifications
give a natural equivalence on test schemes. Homogeneity gives the weighted
dilation law. On affine tests the coordinates in the induced trivializations
are precisely the split Kostant coordinates.
