# Cancellation in the actual induced representations on the active slice

The compact restrictions of induced sections have the same image at
every parameter, by `extendParameterEquiv`. The family
`RationalFamily.fixedSliceNumerator` acts between the source and target
induced spaces at parameter zero. It composes the chart numerator with
source restriction and a linear left inverse to target restriction.
At each complex parameter it agrees with the actual numerator after
transporting the source and target sections.

`RationalFamily.exists_cancelledAdjacentSlice` assumes a cleared scalar
bound for each linear test of that fixed-space numerator on a dense
subset of the unit circle. It applies the polynomial operator division
on the active slice. The quotient acts into the fixed target induced
space. Transport from this space yields an actual linear map at each
parameter and agrees with a polynomial quotient numerator on compact
restrictions.

The quotient commutes with group translation because both orders of
composition with the chart translation are polynomial on fixed compact
restrictions. Multiplying both by the common regular factor gives equal
restrictions, using equivariance of the original numerator. Equality
then follows from density of the factor's nonvanishing locus and
injectivity of compact restriction. The resulting rational family has
denominator nonzero at every parameter of real part zero and recovers
the original denominator and numerator by multiplication by the same
factor.
