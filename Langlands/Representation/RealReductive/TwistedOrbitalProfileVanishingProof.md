# Proof of orbital vanishing at a Casimir transform zero

`twistedOrbitalProfileVanishing` divides the multiplier transform by the factor at the coefficient Casimir value using `casimirProfileDivision`. By the polynomial identity in (M2) and `kFiniteMultiplierEnveloping`, regularizing the density with the original profile gives the same function as regularizing the Casimir difference with the divided profile. `twistedOrbitalMultiplierCocentre` vanishes on the latter by the assumed twisted commutator relation.

`twistedOrbitalIntegral_eq_of_profile_transform` compares two regularized tests whose transforms agree at the specified value. The closed orbit makes each descended test integrable for the quotient measure. A difference profile has zero transform at the specified value, so its orbital integral vanishes. Linearity of integration then gives equality of the two orbital integrals.
