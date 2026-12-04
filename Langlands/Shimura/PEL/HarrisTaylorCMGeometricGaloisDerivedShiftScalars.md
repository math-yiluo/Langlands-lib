# Scalar composites of derived Galois shifts

The hypotheses and notation are those of
[Galois-equivariant normalized finite shifts](HarrisTaylorCMGeometricGaloisShifts.md),
which imports this module.
`cmHarrisGeometricGaloisDerivedShiftInclusion_reduction` and
`cmHarrisGeometricGaloisDerivedShiftReduction_inclusion` state the two
identities below.

Inclusion followed by reduction is multiplication by `m^k` on the
original derived Galois action system. Reduction followed by inclusion
is the same scalar on the shifted system. Here `m` is the coefficient
integer and `k` is the shift of the exponent.

Natural-transformation and action-morphism extensionality reduce the
proof of each identity to the underlying component at an exponent.
The two `app_hom` formulas identify the component maps with the derived
images of the geometric coefficient maps. The composite of these
coefficient maps is the scalar endomorphism at the corresponding
exponent. Functoriality and additivity of derived global sections
preserve that composite and its scalar value. The private lemma
`cmGaloisMapPowSMul` performs this evaluation for any additive functor.

The component formulas come from the
[normalized derived shifts](HarrisTaylorCMGeometricGaloisDerivedShiftMaps.md),
and the coefficient scalar identities from the
[geometric finite shifts](HarrisTaylorCMGeometricCohomology.md).
