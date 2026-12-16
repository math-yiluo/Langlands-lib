# The denominator after crossing a singleton pole

For a singleton move and a marked crossing, `gapPair` consists of the first
slots of the singleton and the target interval. The formula
`alignedPoleOrder_eq` forces the reference height of the singleton to be one
above that of the target. Thus the pair occurs in the aligned coordinate
product, and `remainingDenominator` deletes it. `denominator_eq` factors the
original product into this smaller product times the singleton gap.

`remainingDenominator_mul` derives a second identity on the interval plane.
In `aligned_product_identity` factor both the original denominator and the
residual pole product by the crossed gap. On a punctured transverse line
the denominator is eventually nonzero, so this factor cancels. Continuity
then gives the identity at the base point. The remaining denominator times
the excess zero product equals the product of the aligned equality factors
times `otherGaps`.

At a crossing point with distinct entries the equality factors are nonzero,
and `otherGaps_ne_zero` applies by separation of the marked roots. This proves
`remainingDenominator_ne_zero`. On a crossing chart with distinct real slot
values, `exists_remaining_lower` gives a uniform positive lower bound by the
modulus at zero imaginary height. Each coordinate factor has fixed real part,
so its modulus is at least its modulus on the real slice. The module also
bounds the parameter norm using the Euclidean centre isometry, with at most
linear growth in the imaginary coordinates.
