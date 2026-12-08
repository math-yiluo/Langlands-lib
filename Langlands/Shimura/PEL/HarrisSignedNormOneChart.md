# The matrix chart on the multiplier-one subgroup of the norm-one group

The multiplier-one subgroup of `normOne σ` consists of the same real points
as the kernel of the full multiplier. `normOneUnitaryKernelEquiv` forgets the
intermediate norm-one condition. Its inverse uses the fact that a multiplier
of one has square one. The two maps are continuous by the induced subtype
topologies.

`harrisNormOneUnitaryChart` composes this isomorphism with
`harrisMultiplierOneChart` and the unitary place relabeling
`harrisUnitaryPlaceReindex`. Its `i`th matrix is the real chart matrix at
`eI.symm i`. The chart sends the compact inclusion
`harrisNormOneUnitaryCompactHom` to the corresponding reindexed compact
inclusion. This follows by cancellation of the centralizer chart and its
inverse, followed by projection to the matrix component.

For a real zero-multiplier Lie direction, `normOneUnitaryPointsExp` takes
values in the multiplier-one subgroup because its multiplier is the real
exponential of zero. The chart takes this curve to the matrix unitary
exponential of the reindexed direction. The proof uses
`realMatrixEquiv_realExp` and the compatibility of the exponential with the
continuous evaluation ring homomorphism at a place.

In rank two with a single real place, an element whose matrix is the exchange
matrix acts by exchange conjugation on the multiplier-one subgroup in these
coordinates. The exchange matrix squares to one. The matrix of the inverse
element is thus the exchange matrix as well, and the multiplication formula
for `pointMatrices` yields the conjugation identity.
