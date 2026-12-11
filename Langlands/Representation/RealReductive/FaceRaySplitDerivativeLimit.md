# Derivative limits for the finite samples of a face ray

`CoefficientExpansion.faceRaySplitDerivativeLimit` compares two regrouped
expansions when the normalized face values of one are the derivatives of
the other on an open line in the complementary split component. The
neutral exponents of both expansions lie in a common finite set separated
by the ray. A degree bound on the neutral ray polynomials of the original
function also bounds those of the differentiated function. The coefficients
at that degree satisfy the same derivative identity.

At a degree bounding both expansions, the same finite shifts extract the
two coefficients. The coefficient functions on the line are smooth by
`regroupedFaceSplitDerivative`. Since the shift weights and normalizations
are constant along that line, `pointwiseDerivativeLimitOn` identifies the
derivative of the extracted coefficient. At degrees above the original
bound this identity forces the differentiated coefficient to vanish.
Descending through those degrees proves the inherited bound.

This gives the split-line coefficient comparison used in the
leading-term argument of Langlands, *On the Classification of Irreducible
Representations of Real Algebraic Groups* (1973), Section 4, pp. 67–68.
