# Localizing a root chart

A root factor is the diagonal entry of the infinitesimal column of the chart
at the generic Cartan point. It is linear in the Cartan variables. When this
linear form is nonzero, its total degree is one, so it is irreducible over
the ground field and prime in the multivariate polynomial ring. Inverting
the product of active root factors makes each active entry a unit and
therefore permits formal inversion of the chart.

A scaling that multiplies the Cartan variables by a common nonzero scalar
multiplies each root factor by that scalar. The induced endomorphism thus
extends to the localization by its universal property. This covers both the
scaling of all coordinates and the scaling that fixes the Cartan variables.

The last result compares a value over the full localization with values over
partial localizations inside the common fraction field. If a partial
localization omits each associated class of root factors in turn, the prime
denominator argument in `RootDenominatorRemoval` puts every coefficient in
the polynomial ring. This is the denominator removal used to extend
invariant polynomials from the Cartan subalgebra.
