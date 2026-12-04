# Derived change of CM source cover for the constant diagram in one degree

The hypotheses and notation are those of
[derived source diagrams for exact geometric CM coefficients](HarrisTaylorCMGeometricSourceDerived.md).
This module imports [the source-change theorems](HarrisTaylorCMGeometricSourceDerivedChange.md)
and proves one public theorem,
`cmHarrisGeometricConstantCoefficientSourceDerivedChangeIso_hom_app_single`.
For an arrow `f : k ⟶ l` and the Harris coefficient diagram M in degree d,

```text
dc_f.hom.app M_d
  = DP_f.map (σ_B_l,d(M).hom)
      ≫ σ_P_f,d(B_l.obj M).hom
      ≫ s_d.map a.hom
      ≫ σ_Q_f,d(B_k.obj M).inv
      ≫ DQ_f.map (σ_B_k,d(M).inv),
```

where a is `cmHarrisGeometricConstantCoefficientSourceChangeIso ... f`, the existing ordinary CM source change.

The module first proves a private lemma, `constantChange_app_single_hom`. For
an arbitrary scheme, equivariant étale cover diagram, arrow f, coefficient
diagram N and degree n, it restates the generic theorem
`etaleConstantSourceDerivedChangeIso_hom_app_single` with each
natural-isomorphism component written as the `hom` or `inv` of the component
isomorphism `Iso.app`, for example `(Φ.app N).hom` in place of `Φ.hom.app N`.
Its proof is the generic theorem itself.

The theorem of the module applies this lemma to the scheme X, the actual cover
diagram Y, f, M and d. Through `id` it gives the result the type of the
displayed formula, written in the same `Iso.app` form with the CM notation.
This formula and the statement agree definitionally. The CM restriction,
reindexing and source system definitions unfold to their étale counterparts
inside the compositions and natural-transformation components.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedConstantSingleChangeAssoc.md)
is generated in a module of its own.
