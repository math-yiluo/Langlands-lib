# Matrix coefficient hypotheses for asymptotics

`isEnvelopingCenterFiniteFunction_coefficient` carries a centre-finite
Harish-Chandra vector to a centre-finite smooth function by taking its
matrix coefficient against a continuous linear functional. Differentiating
along \(g\exp(tX)\) gives the coefficient of the differentiated vector.
The kernel of the coefficient map is therefore stable under the real Lie
action and its complexification. The proof transports the quotient action
to the range of the coefficient map. The map intertwines the resulting
enveloping algebra actions, so the coefficient's centre orbit spans the
image of a finite-dimensional subspace.

The coefficient map and Lie action use the convention for differentiating
matrix coefficients in Wallach, *Real Reductive Groups I* (1988), §3.4,
printed pp. 85–86. The result gives the centre-finite hypothesis for
`CoefficientAsymptoticsStatement`.

`isKBifiniteFunction_coefficient` uses the two finite-dimensional compact
orbit spans. Unitarity moves the left group action to the first vector
with the inverse compact element. Expanding that vector in a basis of
its orbit span expresses every translate in a finite sum of coefficient
spaces. Each space is a linear image of the second orbit span, and the
coordinates from the first orbit span appear conjugated.

`exists_temperedCoefficientExpansion` applies the coefficient asymptotics to
an irreducible unitary tempered representation of inner type. Unitarity
and irreducibility give admissibility. The infinitesimal character makes
the smooth right vector centre finite. The continuous central character
restricts to a unitary split character, and the norm of the coefficient
is bounded by the product of the vector norms. The \(L^p\) criterion for
every \(p>2\) now gives nonpositivity of the real parts on the closed
chamber. The face expansions are those of the same chamber expansion.
`temperedCoefficientExpansionReduction` states this implication at the
universes of `TemperedCoefficientExpansionReductionStatement`.
