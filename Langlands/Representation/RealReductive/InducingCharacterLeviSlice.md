# The inducing character on the Levi slice

For \(z\in MA\cap{}^0G\) write \(z=m\exp H\) in Langlands coordinates.
`inducingCharacterLeviSlice` is \(e^{\nu(H)}\Theta_\delta(m)\) at elements regular in \(MA\),
and zero elsewhere. The zero Levi component is taken in \({}^0M\) via `zeroLeviZeroGroupEquiv`.
Multiplying this function by the square root of the absolute Levi discriminant recovers
`inducingCharacterTerm` everywhere on the slice.

Conjugation invariance of `inducingCharacterTerm` implies conjugation invariance of the
function on the slice. The square-root discriminant is invariant under Levi conjugation
and can be cancelled on the Levi-regular locus. That locus is stable under conjugation.
Regularity of \(z\) in \(MA\) implies regularity of \(m\) in \(M\) by `leviGroup_isRegular_iff`.
Thus continuity of \(\Theta_\delta\) on the regular locus gives continuity on the Levi-regular
slice, and `abs_weylDiscriminant_levi` puts the ambient regular slice inside that locus.

For the product measure from `ParabolicLeviSliceCoordinates`, the pullback of a locally
integrable function of \(m\) is locally integrable on the Levi slice. In product coordinates,
a compact neighborhood in the split factor has finite measure, so an integrable restriction of
the function of \(m\) is integrable on a product neighborhood. A regular character is locally
integrable on \({}^0M\) by `locallyIntegrable_fullSliceCharacter`. Multiplication by the
continuous exponential and restriction to the open Levi-regular locus preserve local
integrability.
