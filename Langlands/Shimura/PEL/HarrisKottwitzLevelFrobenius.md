# Geometric Frobenius on the Harris CM torsion stages

`cmHarrisLevelSpecializationIso_geometricFrobenius` identifies the power of the
chosen global geometric Frobenius at a finite place on the Harris torsion-stage
cohomology with `placeGeometricSpecialFrobeniusOperator`, the corresponding
closed-fibre Frobenius pullback with its comparison on coefficients. It uses a
smooth proper model and a finite locally constant extension of the specified
torsion coefficient sheaf, killed by an integer invertible on the trait.

Restriction from the local absolute Galois group preserves powers. Apply
`cmHarrisLevelSpecializationIso_equivariant` to the given power of the local
lift. The residue action on the resulting geometric special-fibre cohomology
is the closed-fibre Frobenius pullback by
`modelCohomologyPullback_geometricFrobenius`.
