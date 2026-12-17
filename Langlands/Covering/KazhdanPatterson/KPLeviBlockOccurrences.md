# Local models on a covered block quotient

The local model in a `TameLeviLine` for a discrete summand spans the
summand by its images under intertwiners, after taking the closure of their
sum. `KPDiscreteLeviBlock.ofCoveredBlock_dense` transfers this conclusion
from a lower-rank realization to the original covered block quotient. Here
`coveredBlockLocalAction` is right translation through the twisted finite
place embedding followed by the full adelic block isomorphism.

To prove this, `ofEquivariant_dense` takes the inverse of the pullback
isometry used in `KPLeviBlockSummand`. Each intertwiner into the pulled
back summand becomes an intertwiner into the original summand by composition
with that inverse. Continuity sends the closed span into the closure of
the sum of the new images, and the inverse carries the pulled back summand
onto the original summand.

`DenseLocalImages.test` records the consequence for any continuous linear
map that is nonzero on the summand. Its closed kernel must miss a vector in
one of the intertwiner images. This supplies local vectors for testing
continuous maps on global spaces.
