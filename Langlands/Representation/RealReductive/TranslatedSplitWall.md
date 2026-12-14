# Translation on the positive split Cartan tube

`splitWallCoefficient` extends the coefficients in the split part of
`HasMatchedWallCoefficients` to all inverse Weyl indices. At a negative
normal rate it is the difference of the compact coefficients at the index
and its reflected partner, multiplied by $i$ times the ratio of the split
and compact denominator derivatives at the wall. It vanishes at all other
indices. This is the coefficient convention of `negativeWallSum` in
`SchmidCartanCoefficientTransfer`.

`basedExpansion_of_matchedWallCoefficients` assumes real coroot evaluations
for the seed parameter. It chooses a transverse ball from the split formula,
then uses openness of the image of its product with the positive half-line.
On this tube `cartanChamberDenominator_eq_slice` identifies the denominators
and `splitWallChart_rate` identifies the exponentials. Expanding the filtered
sum gives a germ based at the fixed Cartan element near each displacement.

`translatedSplitWallExpansion` assumes a compact rank-one wall point, full
zero group, regular chamber sorting element, local conjugation invariance
of the seed on the regular set, a tensor character derivative, a weight
basis with unique shift, and a central element selecting the target among
the shifted characters. `exists_regular_splitWallTube` allows a further
uniform shrinking of the transverse ball. At each displacement the theorem
`basedCartanExpansion_of_uniqueWallShift` then multiplies each coefficient by
`wallShiftFactor` at the wall point. The target parameter may be singular.
The indices still refer to the seed, so equal target rates do not require
any choice of representatives.
