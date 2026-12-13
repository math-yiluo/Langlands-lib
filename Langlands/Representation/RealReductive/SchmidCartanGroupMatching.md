# Determining the split numerator by group Casimir matching

This module combines `RealCartanRankOneRayDensity`, `SchmidCartanRadialMatching`
and `SchmidCartanNormalDerivative` to give a conditional form of the split
numerator in Schmid's formula (72).

For wall weight $\eta_w$, real rate $r_w$, coefficient $c_w$ and complex
normal scale $u\ne0$, `schmidCartanRaySum` sums
$u^{-1}c_w\exp(\eta_w(z)+u r_w t)$. The factor $u^{-1}$ cancels the scale
in the first normal derivative. Thus when a smooth multiplier has zero
normal derivative on the wall, the derivative of the product is the wall
value of the multiplier times `schmidCartanNormalDerivative`.

`schmidSplitCartanExpansion_eq_numerator_of_casimir` applies to a smooth
regular class representative of a group Casimir eigendistribution. It assumes
local expressions for $t$ times that character on the two positive rays.
The split ray has scale one and unknown coefficients. On the compact ray
the coefficients are the prescribed signs on the Weyl subset and zero
elsewhere. The two smooth multipliers have the same nonzero wall values
and zero first normal derivatives near the origin. Group matching therefore
identifies the first derivatives of the normalized exponential sums.

`schmidSplitCartanExpansion_eq_numerator_of_germ` uses the reflected pairs
of weights, opposite nonzero rates, the chamber sign criterion and polynomial
growth at positive infinity for each wall point near zero. Restricting to
an open neighborhood gives the signed numerator identity there. For each
fixed real $t$ both exponential sums are real analytic in $z$, so uniqueness
extends their equality to the entire root kernel. This continuation concerns
the sums. Identifying them with a character outside the original patch would
require further information about the chamber.
