# Derived quotient scalar evaluation in one degree

The hypotheses and notation are those of
[derived scalar comparisons for exact geometric CM source diagrams](HarrisTaylorCMGeometricSourceDerivedScalars.md).
This module imports [the definitions](HarrisTaylorCMGeometricSourceDerivedScalarsDefs.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_eq`,
the whole-isomorphism equality

```text
u_d = s_d.mapIso u_k ≪≫ b_T.symm.
```

The module first proves a private lemma, `singleComparison_evaluation`. For
categories B and C, a functor `F : B ⥤ C`, isomorphisms `i : X ≅ Y`,
`j : Y ≅ Z` and `q : X ≅ Z` in B, and isomorphisms `a : A ≅ F.obj Y`,
`b : T ≅ F.obj Z` and `e : A ≅ T` in C, it assumes

```text
i.hom ≫ j.hom = q.hom,
e.hom = a.hom ≫ F.map j.hom ≫ b.inv,
```

and proves

```text
(F.mapIso i ≪≫ a.symm) ≪≫ e = F.mapIso q ≪≫ b.symm.
```

Its proof applies `Iso.ext`, substitutes the second assumption, cancels
`a.inv ≫ a.hom`, and combines `F.map i.hom ≫ F.map j.hom` into `F.map q.hom`
by functoriality and the first assumption.

The theorem of the module applies this lemma with `F = s_d`, `i = e_k`,
`j = t_k`, `q = u_k`, `a = b_A`, `b = b_T` and `e = t_d`. The first assumption
holds by `rfl`, because `u_k` is defined as `e_k ≪≫ t_k`. The second is the
single-degree recovery formula
`cmHarrisGeometricAssociatedCoefficientSourceDerivedTrivialization_hom_app_single`
of [the derived source diagrams](HarrisTaylorCMGeometricSourceDerived.md),
`t_d.hom = b_A.hom ≫ s_d.map t_k.hom ≫ b_T.inv`. The left side of the
conclusion is u_d by the definitions of e_d and u_d.
