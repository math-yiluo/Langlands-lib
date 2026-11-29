# Lie determinant and dimension of the descended Harris CM action

`PolarizedCoverDescent.determinantDimensionCondition` proves the normalized
Harris determinant and dimension tests for the descended abelian scheme and
rational algebra action. The equivariant chart comparisons identify the
restricted actions with the original chart actions. The normalized Lie
determinant is invariant under these comparisons.

On an open of a finite Lie chart, pullback takes the actual determinant and
the prescribed determinant to their chart counterparts. A stalk map of a
flat scheme morphism is flat and local, hence faithfully flat and injective.
Joint surjectivity supplies such a stalk map at every point of the open.
The structure sheaf therefore detects equality of each section coefficient.

The descended abelian scheme has connected total space over the connected
base and is smooth of a constant relative dimension. The actual chart
isomorphism transports the prescribed dimension to its restriction. After
base change to a geometric point of that chart, both dimensions describe
the same nonempty smooth scheme over a field and therefore agree. Together
with the existing determinant implication for the central trace, this gives
the tests used by the normalized numerical class tower.
`PolarizedCoverDescent.normalizedAction` bundles the positive polarized action
with both object tests of that tower.
