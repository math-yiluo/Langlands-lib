# Derived source change of the scalar-restricted quotient diagram

The hypotheses and notation are those of
[derived source changes of scalar-restricted exact geometric CM diagrams](HarrisTaylorCMGeometricSourceDerivedScalarChange.md).
This module imports
[derived scalar comparisons for exact geometric CM source diagrams](HarrisTaylorCMGeometricSourceDerivedScalars.md)
and contains one definition,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedChangeIso`.
For `f : k ⟶ l` and an integer d it is the isomorphism

```text
v_fd : DP.obj (s_l.obj B_l) ≅ DQ.obj (s_k.obj B_k)
     = σP.app B_l ≪≫ s_kl.mapIso v_f ≪≫ (σQ.app B_k).symm.
```

Its formulas are proved in modules of their own:
[the forward map](HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoHom.md),
[the inverse map](HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoInv.md),
and [the square with the scalar comparison](HarrisTaylorCMGeometricSourceDerivedScalarChangeSquare.md).
