# Removing poles of a scaled standard arrow

`RationalChambers.scaled_arrow` applies the bounded removal criterion to a
standard family after a fixed continuous linear operation on its values and
multiplication by a product of phase polynomials. The operations of interest
are composition on either side by a fixed projection.

The fraction for the standard family is continuous on the given dense
regular set. `rootDenominator` applied with `standardComposition` gives
a denominator factored along restricted root lines. Cancel the original
denominator on the regular set, where it is nonzero. Apply the linear map
to the new numerator and multiply by the finite Laurent expansion of the
scale. This gives the identity required by `boundedRemoval`, which uses
the assumed bound to obtain a pole-free Laurent presentation.
