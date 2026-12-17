# Changing one finite factor of an archimedean power pair

`IsPowerSectionPair` combines the prescribed complex power factors
`HasArchPowerFactors`, the restricted tensor conditions `kpTraceTensorFactors`
and local constancy at all finite places. These are the hypotheses used
for factoring the two global tests into archimedean and finite parts.
They impose no matching condition at finite places.

The lemma `changeAt` replaces a finite pair by arbitrary Schwartz–Bruhat
tests, projecting the cover test to the required coefficient character.
This projection provides the transformation rule at the changed place.
Continuity, compact support and local constancy follow there from the test
space. The cofinite conditions persist by discarding the changed place,
and none of the prescribed complex factors changes.

`levels` gives a common right level and compact support for each singleton
family of finite tensors. It uses the local right level of each distinguished
factor and applies `finiteTensor_levels` to the constant family. This lets
one apply the finite Hecke action even to inputs outside a selected family.
