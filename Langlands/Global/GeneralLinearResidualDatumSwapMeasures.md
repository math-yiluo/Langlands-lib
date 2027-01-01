# Separating measures from the block swap at zero

Work with two blocks of the same rank $r+1$ over a number field, in the
universe-zero setting of `IsRegularSwapEvaluation`. The finite block models
come from the presentations of $T$ and of the dual realization of $T'$.
The infinite block models are identified on $K$-finite vectors with the
place subspaces of these realizations.

## Factors and operators

`swapMeasureFactor` is the product of three real numbers.

* `jointCellFactor` compares the infinite cell measure with the image of
  the product of the local rectangle measures.
* The product of `padicBlockSwapMeasureRatio` over the chosen finite set
  compares the standard finite rectangle measures with the given ones.
* At each infinite place the scale is raised to the number of inversion
  coordinates of the swap, and these powers are multiplied together.

`swapMeasureFactor_pos` proves positivity when every infinite scale is
positive. It uses `jointCellFactor_pos`, `padicBlockSwapMeasureRatio_pos`
and positivity of powers and finite products.

`signedSwapFiniteAtZero` takes the finite numerator value back to the
original order via the inverse pair flip and scales by the specified
constant divided by the denominator at the balanced parameter of zero.
`swapInfiniteAtZero` scales the open-cell numerator by the inverse
denominator at the place parameter of zero. `swapOperatorSum` uses these
outputs in `blockSwapNormalizedJointSum`, with the finite arguments
`padicBlockSwapPoint` at zero and the original flat transports from zero
to zero. The finite constants are free inputs to this formula.

## Identities

`blockSwapGlobalNormalizedValue_zero` expresses the global normalized value
at zero as `swapMeasureFactor` times `swapOperatorSum`. This follows from
`blockSwapNormalizedJointSum_smul`, which pulls the place scalars out
of each tensor product. The determinant twists and height power are one
at zero. The remaining rearrangement uses the product rules for division
and inversion, so the identity holds even with Lean's division by zero.

`IsRegularSwapEvaluation.exists_operatorSum` applies the formula to regular
presentations. It retains regularity, normalization, the specified finite
character factors, irreducible admissible infinite blocks, their model
identities and the same section expansion. The regular evaluation is a
positive real multiple of the resulting joint sum. This isolates the
measure contribution without asserting that the operator sum equals the
section value.
