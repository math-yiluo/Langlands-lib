# From restricted Hecke products to admissible tensors

`allowedLevels` proves `AllowedLevelsStatement`. The proof is a conversion between the two internal definitions of restricted test space.

With trivial central subgroup each Hecke function is supported in a compact set. For a slice obtained by an inclusion admitting a continuous left inverse, take the image of that compact set under the left inverse. At infinity this is the projection onto the infinite coordinates. At a finite place first remove the fixed complementary point by right translation and then project.

Infinite slices belong to the plot-smooth submodule by adelic smoothness. At a finite place the ratio of a varying point and a fixed point lifts to a purely finite adele. Near the fixed point its finite projection belongs to the open subgroup in the Hecke bound. Left invariance then gives local constancy. Both arguments and the compact support property extend to the respective spans. Conversion from plot smoothness to manifold smoothness works for each specified smooth presentation.

A central shift exists precisely when the point belongs to the outside subgroups at all omitted places. Its character value is then one. Thus each restricted product in the symmetric module is exactly a restricted adelic tensor, integrable by the discrete datum. The restricted expansion follows from `RestrictedHeckeStatement` because the centre is trivial and the twist is the identity. Enlarge the expansion threshold using `HeckeLevelsStatement` and the bound on the original test. Span induction gives the tensor condition at every larger level.
