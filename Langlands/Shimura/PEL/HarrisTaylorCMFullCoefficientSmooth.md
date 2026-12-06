# Smoothness of origin evaluation with inverse coefficient action

`cmHarrisFullUntwistedOrigin` evaluates a global form on the frame at the
ball origin, converts the resulting coordinates into the complexified
coefficient module, and acts by the inverse of the real frame.
`isSmoothReal_cmHarrisFullUntwistedOrigin` proves that every coefficient
is a smooth function of the real similitude.

The coordinate ring of the similitude group presents a point by the
coordinates of the unit and its inverse, the multiplier, and its reciprocal.
On the ambient open set where the multiplier polynomial is nonzero, the inverse
unit is expressed by the involution divided by the multiplier. These formulas
give smooth extensions of the four kinds of coordinates of the inverse point.
Evaluating the algebraic representation at the universal similitude and then
specializing its polynomial coefficients along these extensions gives
`cmHarrisFullInverseCoefficient_local`.

The final proof expands origin evaluation in the scalar-extended coefficient
basis. On the intersection of its local domain with the nonzero multiplier
locus, each untwisted coordinate is a finite sum of products of smooth origin
coordinates and smooth columns of the inverse action.
