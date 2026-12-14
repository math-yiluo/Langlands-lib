# Real normal rates and Weyl expansion on a split tube

Let $H$ be the coroot of a normalized real root triple. For the Weyl orbit of
a complex linear parameter $\nu$, `wallNormalRate` is the real part of
$(w^{-1}\nu)(H)$ in the complex chart. If $\nu$ takes real values on every
normalized coroot, this determines the full normal exponent. Indeed, the
pullback result in [RegularReflectionOrbit](../../Algebra/HarishChandra/RegularReflectionOrbit.md)
identifies this value with that of $\nu$ on another coroot.

The partner involution from [RealCartanWallOrbit](RealCartanWallOrbit.md)
negates the real rate, which is nonzero for a free orbit. Linearity gives
$$
(w^{-1}\nu)(z+tH)=(w^{-1}\nu)(z)+t\,\mathrm{wallNormalRate}(w)
$$
for $z$ in the wall kernel, using the chart to evaluate each form.

`exists_splitWallRaySum` assumes a compact rank-one wall point, a theta-stable
Cartan, connected real points in the sense of `IsConnectedRealPoints`,
and a group equal to its zero group. For regular central germs with the
specified parameter and an injectively indexed Weyl orbit, it gives one
family of coefficients in `schmidSplitCartanExpansion` for the split
chamber denominator times the character. The identity holds throughout a
neighborhood of zero in the wall variable and for every positive $t$.
The proof obtains inner type from `connectedRealPointsInnerType`, applies
`exists_splitWallExpansion` from [RealCartanSplitWallTube](RealCartanSplitWallTube.md),
and substitutes the decomposition of each exponent in the finite sum.
