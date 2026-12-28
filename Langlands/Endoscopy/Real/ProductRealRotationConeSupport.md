# Detecting the cone in a class support

Fix the complexification $E$ of a real chart with signs $z$ used in a rotation model. `Frame.InRotationCone` tests an oriented class $X$ by asking for an oriented integral exponent $\xi$ whose lifted weight belongs to its class support and for which `whittakerCovector m` belongs to the asymptotic cone of the full real special orbit of `rotationDifferential hn ρ E ξ`.

Assume degree $2(m+1)$ with $m>0$, a chamber with least weight zero, a matching discrete parameter with an oriented chamber placement, and the hypotheses of `Frame.spectralSigns_of_mem`. These include connected real points, compact Cartan with preconnected subgroup, positive system, independent frame forms, Haar measure on the norm-one group and the rotation model. The square root $\rho$ of the form parameter satisfies $\bar\rho=-\rho$ for even $m$ and $\bar\rho=\rho$ for odd $m$.

## Independence from the exponent

`specialOrbit_of_mem` computes the same orbit for **every** oriented exponent in the support. The result is `signedOrbit` with signs `supportSigns hn z X` and the descending chamber weights. Indeed, `spectralSigns_eq_supportSigns` and `spectralSigns_of_mem` identify the signs with those obtained by sorting the given exponent. Write it as a move of the chamber exponent by `OrientedSpectrum.iff_move`. Then `Chamber.sortedSigns_exponent` gives the placed signs and `Chamber.specialOrbit_exponent` computes the orbit.

Every oriented class has a supporting exponent by `exists_supportExponent`. Thus `inRotationCone_iff_signed` tests the signed orbit directly and `inRotationCone_iff_of_mem` allows any such exponent. In particular the test is unchanged by replacing the compatible square root.

## Orientation and existence

By `specialOrbit_differential_eq`, the signed orbit agrees with the orbit of the ordered differential in any chart with these same signs. This gives `inRotationCone_iff_reference`. There is such a chart stably related to $E$ by `realEllipticStable.range`, since `supportSigns` preserves the number of positive planes. Hence `inRotationCone_iff_stable` recovers a compatible reference from the test in $E$, and `inRotationCone_iff_chart` proves equivalence with the unrestricted existential test `HasConeChart`.

The ordered cone theorem `ConeReference.frame` now forces the supporting signs to be alternating. Conversely, suppose the alternating signs have the correct number of positive planes and the Whittaker covector belongs to the asymptotic cone for their signed orbit at the prescribed weights. Surjectivity in `supportSigns_bijective` supplies a class with exactly these signs, which passes the test. This is `exists_inRotationCone_iff`. The cone condition on the alternating orbit remains an input to this direction. The results concern coadjoint orbits and give no criterion for a representation to admit a Whittaker functional.
