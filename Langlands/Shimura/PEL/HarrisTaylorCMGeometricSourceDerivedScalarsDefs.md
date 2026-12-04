# Derived scalar comparisons for exact geometric CM source diagrams: definitions

The hypotheses and notation are those of
[derived scalar comparisons for exact geometric CM source diagrams](HarrisTaylorCMGeometricSourceDerivedScalars.md).
This module imports
[derived source diagrams for exact geometric CM coefficients](HarrisTaylorCMGeometricSourceDerived.md)
and contains the three definitions of that page, in this order:

- `cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedObject`, the
  object `B_d = s_d.obj B_k`;
- `cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso`, the
  scalar comparison `e_d = s_d.mapIso e_k ≪≫ b_A.symm : B_d ≅ A_d`;
- `cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization`,
  the evaluation `u_d = e_d ≪≫ t_d : B_d ≅ T_d`.

It also proves
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso_trivialization`,
the equality `e_d ≪≫ t_d = u_d`, by `rfl` from the definition of u_d.

The theorems about e_d and u_d are proved in modules of their own:
[the forward](HarrisTaylorCMGeometricSourceDerivedScalarsIsoHom.md) and
[inverse](HarrisTaylorCMGeometricSourceDerivedScalarsIsoInv.md) scalar
comparison, [the whole evaluation](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationEq.md),
and its [forward](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationHom.md)
and [inverse](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationInv.md) maps.
