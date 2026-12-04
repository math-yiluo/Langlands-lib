# Forward derived quotient scalar evaluation in one degree

The hypotheses and notation are those of
[derived scalar comparisons for exact geometric CM source diagrams](HarrisTaylorCMGeometricSourceDerivedScalars.md).
This module imports [the whole evaluation](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationEq.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_hom`:

```text
u_d.hom = s_d.map u_k.hom ≫ b_T.inv.
```

Its proof applies `Iso.hom` to both sides of the whole-isomorphism equality
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_eq`
(`congrArg Iso.hom`). The forward map of `s_d.mapIso u_k ≪≫ b_T.symm` is
`s_d.map u_k.hom ≫ b_T.inv` by definition.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedScalarsTrivializationHomAssoc.md)
is generated in a module of its own.
