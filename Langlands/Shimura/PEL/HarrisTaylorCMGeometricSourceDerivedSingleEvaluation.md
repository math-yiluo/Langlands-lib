# Derived CM coefficients on a fixed cover in one degree

The hypotheses and notation are those of
[derived source diagrams for exact geometric CM coefficients](HarrisTaylorCMGeometricSourceDerived.md).
This module imports the definitions of
[the derived functors](HarrisTaylorCMGeometricSourceDerivedFunctors.md)
and proves one theorem,
`cmHarrisGeometricAssociatedCoefficientSourceDerivedTrivialization_hom_app_single`:

```text
dt_k.hom.app M_d
  = σ_F_k,d(M).hom ≫ s_d.map (t_k.hom.app M) ≫ σ_B_k,d(M).inv.
```

The proof specializes the generic theorem
`etaleAssociatedSourceDerivedTrivialization_hom_app_single` at the Harris
coefficient diagram M. In the specialized formula the two outer maps appear as
components `(H.mapDerivedCategorySingleFunctor d).hom.app M` and
`(H.mapDerivedCategorySingleFunctor d).inv.app M` of natural isomorphisms.
`Iso.app_hom` and `Iso.app_inv` rewrite them as the forward and inverse maps
of the component isomorphisms `(H.mapDerivedCategorySingleFunctor d).app M`.
`cmHarrisGeometricAssociatedCoefficientSourceDerivedObjectIso` and
`cmHarrisGeometricConstantCoefficientSourceDerivedObjectIso` are defined as
exactly these components. The rewritten formula is therefore the statement
after these two definitions are unfolded.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedSingleEvaluationAssoc.md)
is generated in a module of its own.
