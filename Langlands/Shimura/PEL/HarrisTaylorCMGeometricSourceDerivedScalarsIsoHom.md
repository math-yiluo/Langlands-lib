# The forward derived scalar comparison in one degree

The hypotheses and notation are those of
[derived scalar comparisons for exact geometric CM source diagrams](HarrisTaylorCMGeometricSourceDerivedScalars.md).
This module imports [the definitions](HarrisTaylorCMGeometricSourceDerivedScalarsDefs.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso_hom`:

```text
e_d.hom = s_d.map e_k.hom ≫ b_A.inv.
```

The module first proves a private lemma, `singleComparison_hom`. For
categories B and C, a functor `F : B ⥤ C`, an isomorphism `i : X ≅ Y` in B
and an isomorphism `a : A ≅ F.obj Y` in C, it states

```text
(F.mapIso i ≪≫ a.symm).hom = F.map i.hom ≫ a.inv,
```

and its proof is `rfl`. The theorem of the module is this lemma for
`F = s_d`, `i = e_k` and `a = b_A`. Both sides agree definitionally, because
e_d is defined as `s_d.mapIso e_k ≪≫ b_A.symm`.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedScalarsIsoHomAssoc.md)
is generated in a module of its own.
