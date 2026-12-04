# Derived change of CM source cover

The hypotheses and notation are those of
[derived source diagrams for exact geometric CM coefficients](HarrisTaylorCMGeometricSourceDerived.md).
This module imports the definitions of
[the derived functors](HarrisTaylorCMGeometricSourceDerivedFunctors.md).
It proves the source-change theorems on cochain representatives and the
compatibility of evaluation with source change, each with its `@[reassoc]`
variant:

- `cmHarrisGeometricAssociatedCoefficientSourceDerivedChangeIso_hom_app_Q_obj`
  and `cmHarrisGeometricConstantCoefficientSourceDerivedChangeIso_hom_app_Q_obj`
  compute da_f and dc_f at the localization of a cochain complex T: localization of
  the actual termwise source change between the canonical factorization
  isomorphisms. They specialize `etaleAssociatedSourceDerivedChangeIso_hom_app_Q_obj`
  and `etaleConstantSourceDerivedChangeIso_hom_app_Q_obj`.
- `cmHarrisGeometricAssociatedCoefficientSourceDerivedTrivialization_sourceChange`
  is the square of natural transformations
  `whiskerRight(dt_l.hom, DP_f) ≫ dc_f.hom = da_f.hom ≫ whiskerRight(dt_k.hom, DQ_f)`,
  and `..._sourceChange_app` is its value at every derived coefficient object.
  They specialize the generic derived evaluation square.

The main page states the formulas in full.
