# Smooth inputs on archimedean covers

`KPTraceCoverData.ArchCoverPowersAt` collects the local properties needed to
use a family of powers in the archimedean product. It requires compact symmetry
at index one, a common positive scale for the convolution law, and the smooth,
continuous, compactly supported anti-genuine input conditions `kpTraceInputAt`
at every index. Index zero denotes the first factor.

At a complex place `archCoverPowersAt_complex` combines the scaled power law,
compact symmetry and input properties of `ComplexPlace.coverPower`. For a real
place and a double cover, `archCoverPowersAt_real` uses the spin powers with
positive scale and a two-sided Haar measure. The spin symmetry gives the
anti-genuine transformation law. To verify smoothness at a point, take a local
smooth function of the projected real matrix, precompose with left multiplication
by the projection of the point and evaluate matrix entries at the real place.
Continuity of translation puts the argument in the chosen neighborhood.

Multiplying every member by the same positive constant preserves the conditions
by the rescaled convolution law and linearity of the smooth test space.
`archConvolution_of_powers` takes the first and the index-$j$ inputs at each
infinite place and applies the power law to express the member of index $j+1$
as a nonzero multiple of their convolution. There is no hypothesis on the
finite components of this family.
