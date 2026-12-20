# Realizing induced models over two fields

`InducedLieDiagram.Frames` specifies a finite-dimensional real inner product
space and linear coordinates on the real cocharacters of each occurring
subsystem. `InducedLieDiagram.LocalData` gives local Levi data and an integral
`LocalLieFamily` in those coordinates for every subsystem over one field. The
Levi groups are quasi-split and the stabilizer measures give their largest
compact subgroups mass one.

`LocalRealizationStatement` takes two such systems with the same diagram and
frames. Assume the order of the original Weyl group is invertible in both
separable closures. There exist realizations of the diagram in the two fields
whose ordinary families are the prescribed ones, and whose parameter towers
satisfy `LocalInducedModels`. In particular each realization has one torus
for each initial regular parameter, with identifications to the rational
stabilizers at every ordinary class of every occurring subsystem. The field
tori are constructed separately over the two fields.

This internal construction combines `LocalStabilizerChartStatement` and
`RestrictedChartStatement`. The diagram supplies the restriction of the
parameter and the full stable recursion. The local families supply actual
orbit representatives and Haar measures. The geometric charts permit all
of their stabilizers at a fixed parameter to be compared with the torus
at the initial node. This result assumes the diagram and the local families.
It concerns their realization and makes no comparison of the numerical
values of the individual integrals.
