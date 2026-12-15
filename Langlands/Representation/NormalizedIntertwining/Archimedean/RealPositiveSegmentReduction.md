# The diagram from induction of individual rank-two segments

`SingleTranslation.realPositiveSegmentReduction` proves the point image equality and holomorphy in `DiscreteSeriesSegmentDiagramAtPointStatement` assuming `RealPositiveSegmentInduction`.

## Identification assumed

Let a rank-two irreducible admissible real block have unitary discrete parameter induced from a complex character of exponent $z$ and weight $w$. Write $r=k+1$ and $u=z+k/2$. Consider a centered segment quotient of length $r$ built from this block. Use paired coordinates, the upper parabolic with two equal halves and block diagonal Levi projection. On a parabolic line including the determinant twist, prescribe the differential by the block traces with coefficients
$$u+w/2+1/2,\qquad u-w/2-r+1/2.$$
The hypothesis identifies the pair module of the segment quotient as cohomologically induced from any such line in the degree of the parabolic. The ordering puts the positive weight contribution in the first half. The implication proved here does not establish this identification.

## Reduction

`positiveFlag` obtains a line for the diagonal `positiveDiagonal k m d` from `flagLine` using discrete parameter $-(w/2+m)$ and integer weight $-(w+2m)$. The compact powers are $0,-w-2m-r$. The Levi character has the required diagonal values by `realFlagLeviCharacter_diagonal`.

For a fixed segment built from a character, `realCharacterSegmentLine` and `realDiagonalFixedCharacter` give the required estimates. For a fixed rank-two parameter use the identification with $m=0$. `realDiagonalLineCharacter` gives the character and `realSingleSegmentSpectrum` bounds the tensors.

For the segment with larger positive discrete parameter, `realRaisedSegmentExistence` supplies a new segment with weight $w+2m$. Its unshifted diagonal is the original diagonal raised by $m$ on the first half and lowered by $m$ on the second. By `realSegmentBottomScalar` the bottom quotient contributes precisely the opposite differential. The tensor product is a line, so the same identification applies to the original segment with this tensor coefficient. `realSingleSegmentQuotient` now gives the central projection. `realPositiveSegmentStrings` verifies its shifted support and `realSingleSegmentSpectrum` bounds all the required tensors of the raised segment.

Taking $m=k_0$ and updating just this block and its quotient verifies `RealUpperProjectedShifts`. Applying `realProjectedShiftReduction` completes the implication.
