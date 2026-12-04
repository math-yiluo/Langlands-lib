# Inverse derived quotient scalar evaluation in one degree

The hypotheses and notation are those of
[derived scalar comparisons for exact geometric CM source diagrams](HarrisTaylorCMGeometricSourceDerivedScalars.md).
This module imports [the whole evaluation](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationEq.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_inv`:

```text
u_d.inv = b_T.hom ≫ s_d.map u_k.inv.
```

Its proof applies `Iso.inv` to both sides of the whole-isomorphism equality
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_eq`
(`congrArg Iso.inv`). The inverse map of `s_d.mapIso u_k ≪≫ b_T.symm` is
`b_T.hom ≫ s_d.map u_k.inv` by definition.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationInvAssoc.md)
is generated in a module of its own.
