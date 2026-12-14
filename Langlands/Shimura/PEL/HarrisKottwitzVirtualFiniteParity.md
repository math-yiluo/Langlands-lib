# The finite parity test for local polarization changes

Let $M$ be the field generated over the CM centre by the rational similitude and let $T$ be its fixed field. `VirtualDifferences.FiniteParity` counts the failed quadratic norm tests among the finite places, taking all scalar adjustments to be one. The count is taken over the distinguished prime and a finite set containing the away support. Enlarging the set adds only successful tests, by `VirtualChange.evenAt_one` under the division hypothesis.

`VirtualDifferences.unobstructed_iff` expresses `Unobstructed` as the disjunction of odd degree $[T:\mathbb Q]$ and `FiniteParity`. This refines the norm-coordinate formulation of the localization step in `HarrisKottwitzVirtualCorrection`.

* In degree $2k$, a scalar $a$ contributes $a^{2k}$ to the norm, already the norm of the scalar $a^k$ in the quadratic tensor algebra. Multiplying or dividing by that unit proves `evenAt_cancel_scalar` at every place. The real test at one succeeds.
* In odd degree the scalar $-1$ contributes $-1$ at infinity. The tensor product of the imaginary quadratic field with the reals is the complex field, where the norm is the squared absolute value. Thus `not_evenAt_neg` lets the real adjustment change the count by one whenever the finite count is odd.

This criterion concerns arbitrary finite families. Establishing finite parity for a specific matching family in even degree requires additional arithmetic information.
