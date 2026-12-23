# Cancellation on planes approaching an ordered exponent

Let $s$ have nonincreasing real parts. Let $q$ count the increasing pairs of
equal labels with difference of exponents one, and $m$ be twice the number
of increasing pairs with both labels and exponents equal.
`DatumGramContour.HasSignedSegments` strengthens `HasScaledSegments` at
scale exponent $q$ by requiring the sum over the stabilizer of the matching
Weyl terms, for each fixed test translation, to satisfy a local bound
$A T^q\|z-s\|^m$ near $s$ on the moving planes.

`HasDominantBounds.signed_segments` constructs such coefficients from
`HasDominantBounds` and `HasEqualitySigns` for equal ranks and a smooth
compactly supported test function. Real slots on the moving planes are
$(1+T^{-1})\Re s$ for $T\ge1$. The other endpoint is ordered with real
gaps at least two for increasing pairs of equal labels. On that plane the
coefficients agree with the original ones times the wall multiplier for
all the unmatched pairs among those labels.

The construction uses `scaled_segments_factored`. In the sum over the
stabilizer, `matchedUnitProduct_comp` makes the denominator independent
of the permutation, so it factors out of both finite sums. The remaining
numerator includes the common entire quotient of the multiplier.
`HasEqualitySigns.local_bound` bounds its sum by $A\|z-s\|^m$. Dividing
by the denominator of norm at least $T^{-q}$ gives the claimed estimate.
The sign identity is a hypothesis on the original coefficients.
