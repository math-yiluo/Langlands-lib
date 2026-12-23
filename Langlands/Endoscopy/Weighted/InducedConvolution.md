# Splitting measured products on every induced face

The splitting in Halleck-Dubé, Definition 16.7 and Lemmas 16.14–16.15,
pp. 152–155, can be applied repeatedly to a collection of places. For
this purpose the product must describe the integrals on the proper
Levis of an induced group as well as on the group itself. This module
derives that assertion from `InducedCutEquiv`, `InducedCutRows` and
`LeviBlock.product_value`.

`InvariantCut.convolution` combines two tables of ordinary values on
subsystems. At a subsystem $R$ admitted in $N$ it sums over pairs of
original Levis with coefficient $d_M^N$. Each table contributes its value
on the cut of $R$ when that cut is elliptic in the corresponding Levi,
and zero otherwise. `admits_unique` makes the choice of $N$ immaterial.
The definition gives zero on subsystems admitted nowhere.
`convolution_ordinary` records the resulting ordinary splitting for a
partition with the two given tables on its parts.

For a Levi $L$ of the induced group, `convolution_nodeAt` evaluates this
convolution at the subsystem of $L$. The only nonzero determinants involve
cuts below the lift of $L$. Intersecting first with that lift leaves the
smaller cuts and their ellipticity tests unchanged. We may therefore
sum over the same present cuts as for $R$. The order equivalence `cutEquiv`
reindexes this sum by induced Levis. Equality of the bottom flats, equality
of lifted flats and reflection of order identify the determinants even
when the upper index is a proper Levi (`d_liftCut_at`). Finally
`d_fixedSpaces` expresses these determinants in the fixed subspace used
for the measured blocks. Thus `product_nodeAt` identifies the face values
of the product with the convolution whenever both input tables agree
with the respective blocks on all faces of the row.
