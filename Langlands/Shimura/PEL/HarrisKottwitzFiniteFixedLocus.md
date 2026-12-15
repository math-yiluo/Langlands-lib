# Finiteness of the geometric Hecke fixed points

`PointCountHeckeCoefficients.finite_fixedPoints` proves finiteness at
sufficiently small target level for every positive Frobenius power. It
uses the étaleness of the first leg supplied by the Hecke coefficient
data. The source level is contained in the target level. Thus
`integralRepresentabilityExistence` gives separatedness and finite type
for both representing schemes. These properties persist on the trait and
its geometric special fibre. Étaleness persists by the pullback square for
the geometric level map.

The geometric argument is `finite_fixedPoints_of_pullback`. The base
change of the finite-field model Frobenius is identified with the given
twist by the two pullback projections, as in
`EtaleFrobeniusCorrespondenceLefschetzReduction`. The equivalence
`fixedPointOverEquiv` expresses the fixed-point equations as the equalizer
condition on rational points. To use the geometric fixed-locus theorem
`finite_fixedRationalPoints_of_etale_frobenius`, the proof equips the
correspondence with the tensor unit at an auxiliary prime different from
the characteristic and the zero coefficient map. Its fixed locus depends
only on the legs. Applying the theorem to the equalizer gives finiteness
without requiring properness. The specialization to the trait uses
`placeGeometricSpecial_isPullback` and the projection identities of
`placeGeometricSpecialFrobenius`.
