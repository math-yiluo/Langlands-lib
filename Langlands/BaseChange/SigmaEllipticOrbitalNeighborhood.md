# Persistence of twisted orbital nonvanishing at a σ-elliptic point

`exists_isOpen_sigmaElliptic_orbital_ne_zero_of_point` gives an open neighborhood
of a σ-elliptic point where a fixed test has nonzero twisted orbital integral
for compatible measures. The conclusion supplies centralizer and quotient
measures for the fixed ambient Haar measure at every point of the
neighborhood.

The proof obtains normalized orbital measures from
`regularOrbitalProfileExistence`. The coefficients of the cyclic norm are
continuous, invariant under twisted conjugation, and separate σ-regular
twisted classes by `exists_twistedConj_of_cyclicNorm_coefficients_eq`. Thus
`RegularOrbitalProfileData.isLocallyConstant_twistedOrbitalIntegral` gives a
neighborhood in the open σ-regular set on which the normalized orbital
integral is constant. Comparing the initial measure with the normalized
one changes the initial value by a positive scalar, by
`exists_twistedOrbitalIntegral_eq_smul_of_isCompatible`. Intersecting with the
open σ-elliptic set gives the claimed neighborhood.

This implements the open nonvanishing neighborhood used in Arthur–Clozel
(1989), Chapter 1, proof of Proposition 2.7, printed p. 16.
