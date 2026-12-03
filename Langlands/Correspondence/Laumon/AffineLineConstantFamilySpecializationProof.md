# Affine-line constant-family specialization

`affineLineConstantFamilySpecialization` proves
`AffineLineConstantFamilySpecializationStatement`. It is the affine-line case of
SGA 4½, *Th. finitude*, Corollaire 2.16 (p. 243) used in Laumon (1987),
(2.3.2.1)(i), p. 160.

Extend the bounded constructible complex by zero to the projective line and apply
`isIso_chartSpecialization_of_properCurve_constantFamily` to the extended complex.
The map from the supplied affine family to the projective family is the base change of the
standard affine open immersion. Open exchange restricts the specialization isomorphism
to the strict chart of the affine family. The unit of the adjunction between extension by
zero and restriction identifies the restricted complex with the original complex.
The comparison for composite derived pullbacks gives the specialization map in the statement.
