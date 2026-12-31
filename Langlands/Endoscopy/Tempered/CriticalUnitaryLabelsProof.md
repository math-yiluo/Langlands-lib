# Twists of the unitary representatives and their spherical spectra

`criticalUnitaryLabels` proves `CriticalUnitaryLabelsStatement`. The two parts use different consequences of the central character of a determinant twist. If the original central character is \(\omega\) and the rank is \(n\), the new one is \(\chi^n\omega\).

## Unitary normalization

`UnitaryLabels.polynomials` starts with a cuspidal realization trivial on the split centre and any spectral presentation of it. By `cuspidalSplitCentreUnitaryCentralCharacter` its central character is unitary. Twisting by a unitary Hecke character preserves this property. Exhaustiveness in the given rank supplies a label of the twisted isomorphism class. `IsoClass.HasSpectralSystem.eigenvalues_eq` identifies the spectrum of the label's chosen presentation with that of the actual twisted presentation away from both exceptional sets. The latter spectrum multiplies every eigenvalue by the finite uniformizer value of the character. The polynomial assumption on the chosen presentation now gives `CuspidalPolynomials`.

## Rational shifts

`UnitaryLabels.recover` compares two unitary central character classes twisted by rational norm powers. Equality of the resulting classes forces the ranks to agree. The intertwiner transports the two central characters to the same representation, where uniqueness gives equality. On the positive real scalar idele with parameter \(\exp(1)\), the norm of the central character after shifting by \(q\) is
\[
    \exp(q[K:\mathbb Q])^n.
\]
Here `NormPowerTwist.normPower_full_expUnit` evaluates the norm power and the original unitary factor has modulus one. Positivity of \(n\) and \([K:\mathbb Q]\) gives equality of the shifts. `CuspidalCommonSplitCentreTwist.isoClass_eq_of_twist_eq` cancels the common twist.

`UnitaryLabels.twists` sends every pair of a label and a shift to this actual twisted class. Recovery and distinctness of the original classes give injectivity. The determinant twist of the chosen presentation supplies the attached system. The uniformizer value is \(q_w^{-q}\), with \(q_w\) the absolute ideal norm. `satakeProduct_scale` gives the shifted characteristic polynomial. Reversal gives the Euler denominator by `Matrix.reverse_charpoly` and `Eigenvalues.charpolyRev_diagonal` applied to a tuple representing the spectrum. This constructs `HeckeEulerBlocks.Twists`. Its rigidity theorem with the assumed Euler constituent recovery proves the last implication.
