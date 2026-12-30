# Integrating the comparison identity

`faceComparison` proves `FaceComparisonStatement`. The calculation stays on
the fixed quotient of the real group by the neutral Levi centralizer.

For each height with integrable densities, pull the common discriminant
factor out of the finite sum and move the scalar coefficients and sum into
the integral. Choose a representative of a quotient point.
`heightFamilyZeroValue` identifies each geometric weight with the spectral
value of the corresponding induced family. Factor out the common character
and test function term. For the original sum, the Levi roots at the empty
face are the whole root set and the chamber restriction is the identity.
For the modified sum, apply `modifiedProduct` to the height family of the
representative and distribute the common factor across the sum of faces.
The resulting terms are the descended face densities. Integrate them using
absolute integrability once more.

This gives both identities eventually along the regular approach. For
prescribed face limits, the original sum therefore tends to the limit at
the empty face. For the modified sum, multiply each face limit by the
residual prime value given by `modifiedProduct` and add the finitely many
limits. `realCorrectionComparison` supplies nontriviality of the approach
filter, so the two limits compute the `limUnder` values defining the
elementwise integrals.
