# Comparison with scaled presheaves

`cmScaledPresheaf` assigns the unscaled object to every scaled level.
For a transporter of scaled levels, it multiplies the given pullback
by the power of the coefficient prime indexed by the difference of the
exponents. Differences add along composable scaled transporters.

Let `G` be a presheaf on scaled levels whose value at each scaled level
is identified with an object attached to the underlying level, and let
`η` compare `G` followed by a linear functor `Q` with this scaled presheaf.
`cmScaledComparisonAt` is the resulting comparison at a scaled level, and
`cmScaledComparisonAt_naturality` records its naturality along scaled
transporters.

`cmScaledComparisonAt_raise` shows that the comparison does not depend on
the exponent when the identity transporters raising the exponent act by the
corresponding power of the coefficient prime: both sides of the naturality
square for such a transporter carry the same nonzero scalar, which cancels.
`cmScaledComparisonAt_descent` applies naturality to the least admissible
lift of a transporter (from `HarrisTaylorCMScaledDescent`) and divides by
the power of the coefficient prime in that lift. This is exactly the square
for the map of `cmScaledDescent`.

`cmScaledDescentIsoOfScaledNaturality` assembles these squares into a natural
isomorphism between `cmScaledDescent` followed by `Q` and the original
presheaf on small CM levels.
