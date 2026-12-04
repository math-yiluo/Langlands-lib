# The Jacquet module of the overlap at the identity cell

In the geometric lemma for the reverse product of overlapping segments, the
identity piece starts with the whole later block and the two consecutive
factors of the earlier block's normalized Jacquet module. Refined Jacquet
restriction turns these into the tensor of the three actual representations.
The comparison carries their action through the identity intersection
transport. Refined induction groups the first two coordinates into the
normalized union-block product and leaves the intersection factor as it is.

`localFieldRefinedJacquetTensor` combines the one-block Jacquet equivalence
with the supplied normalized Jacquet equivalence at the cut.
`transportedPieceEquiv` compares the two actions on the three common
coordinates. After applying `refinedInductionTensor`, the one-block
induction equivalence removes the induction on the intersection factor.
This gives the identity term used in step (2) of Zelevinsky's Proposition
4.6, printed p. 186.
