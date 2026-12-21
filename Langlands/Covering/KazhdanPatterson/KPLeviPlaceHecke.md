# Reduction of the Hecke bounds to finite places

`HasSmallCompressions` means that every neighborhood of the identity contains
a subgroup with finite-dimensional compressed Hecke algebra.
`HasScalarCompression` at a given subgroup requires finite dimension and
scalar action of the algebra on the fixed space. These are the two local
conditions in `HasLocalHeckeBounds`, separated to account for the different
local groups in `KPLeviFinitePowerProduct`.

For a finite group acting by unitary operators, the trivial subgroup works
in every neighborhood. Its compressed operators give a monoid homomorphism
since the fixed space is the whole space. The span of their finite range
contains the Hecke algebra by `heckeAlgebra_le` and `Algebra.adjoin_eq_span`.
This proves `HasSmallCompressions.of_finite`.

At an infinite place the local group for `finitePowerMap` is the kernel of
the projection from the cocycle extension. It is finite since it is the image
of the roots of unity. At a finite place `powerPlaceEmbedding` is the usual
local embedding restricted to the determinant-power subgroup with codomain
in the adelic power group. The formula `finitePowerMap_single` follows from
`restrictedSubgroupMap_single` and identifies the action on that coordinate.

Thus `KPTraceCoverData.powerHecke_of_places` deduces `HasPowerHeckeBounds`
from small compressions at every finite place and scalar compression at the
distinguished levels at almost every finite place. For the second assertion
one can include all infinite places in the finite exceptional set. The
finite-place hypotheses are inputs to this reduction.
