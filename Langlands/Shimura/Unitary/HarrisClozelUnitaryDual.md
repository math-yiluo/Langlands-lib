# Duality on the unitary chart

`unitaryDual` restricts `linearDual` to the unitary points of the chart. It is an involution preserving the unitary level. On cosets its effect on Iwasawa exponents is negative reversal. When the CM field is unramified at the rational prime, `unitaryDual_hecke` shows that every rational spherical Hecke function has the same value at the dual point and at the inverse point.

## Origin and proof

The construction is derived from the antidiagonal form of the chart involution in `UnramifiedChart.involution_eq`. The image of `chartUnit` is the fixed subgroup of `chartTwist`, by the unitary condition transported through `chartLinearEquiv`. Inverse antidiagonal transpose commutes with the twist by the entry formula, so it restricts to the unitary group. The statements on integral points, diagonal powers and upper unipotents follow from the corresponding matrix assertions for `linearDual`.

To compare with inversion on double cosets, `reversalMatrix` uses the antidiagonal matrix `maxWittGram` at every place. It belongs to the integral level and is fixed by the twist. For a diagonal point of the unitary torus, conjugating the inverse by this matrix gives the dual point, since diagonal matrices are symmetric. The decomposition `exists_unitary_cartan` then reduces the Hecke function identity to this torus calculation by bi-invariance.
