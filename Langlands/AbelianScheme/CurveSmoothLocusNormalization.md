# Normalization of a reduced curve in its smooth locus

For a proper scheme over a field, `isFinite_fromSmoothLocusNormalization_of_isProper`
proves that the relative normalization in the smooth locus is finite over the
original scheme. The smooth locus is Noetherian and regular. Its finitely many
integral clopen pieces form a disjoint open cover, so `sigmaIsoOfDisjointOpenCover`
identifies it with the coproduct of those pieces. The universal property of
relative normalization compares the normalization in this coproduct with the
coproduct of the relative normalizations in the pieces. Each piece is an integral
open subscheme, to which `Scheme.Hom.isFinite_fromNormalization` applies. The
finite coproduct of these finite morphisms is finite. [Stacks Project, Tag 035L](https://stacks.math.columbia.edu/tag/035L)

Suppose further that the scheme is reduced, the field is perfect, and the scheme
has dimension at most one. `curveSmoothLocusNormalization_properties` gives
surjectivity, a dimension bound of one, and smoothness of the normalization
over the field. The finite map has closed image containing the dense smooth
locus, hence is surjective. Specializations between distinct points stay strict
under the finite map, so the dimension bound transfers. The relative normalization
in a normal Noetherian source has normal local rings. In dimension at most one
these local rings are regular, and regularity implies smoothness over the perfect
field. [Stacks Project, Tag 0BXR](https://stacks.math.columbia.edu/tag/0BXR),
[Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
