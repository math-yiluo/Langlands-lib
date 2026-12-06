# The real group and compact charts on the Harris multiplier-one component

`harrisNormOneGroupChart` identifies the multiplier-one subgroup of the norm-one
slice with the unitary matrix group attached to the Harris signatures. The
proof first identifies the subgroup with the kernel of the real multiplier.
The unitary group of the real scalar extension identifies with that kernel by
`AlgebraInvolution.unitaryEquivKernel`. The Harris matrix algebra equivalence
preserves the involution and therefore transports the unitary groups. On units
the maps are continuous by continuity of the real-linear matrix chart and its
inverse. Subgroup topology gives continuity on the two groups.

The inverse chart agrees on the matrix compact subgroup with the group map of
`harrisNormOnePairInclusion`. The stabilizer chart identifies its image with the
compact factor `harrisCompactFactor` of the actual archimedean centralizer. This
gives `harrisNormOneCompactChart` and the compatibility of the group maps used
for the pair and the Hilbert representation.
