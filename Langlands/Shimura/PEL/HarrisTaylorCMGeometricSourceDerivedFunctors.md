# Derived CM coefficients on a fixed source cover and derived source-change functors

This module holds the definitions and instances of
[derived source diagrams for exact geometric CM coefficients](HarrisTaylorCMGeometricSourceDerived.md),
which imports it. The hypotheses and notation are those of that page.

For a fixed source index k it defines the derived associated and constant
source functors `cmHarrisGeometricAssociatedCoefficientSourceDerivedFunctor`
and `cmHarrisGeometricConstantCoefficientSourceDerivedFunctor` (DF_k and DB_k),
their `CommShift ℤ` and `IsTriangulated` instances, the derived evaluation
isomorphism `cmHarrisGeometricAssociatedCoefficientSourceDerivedTrivialization`
(dt_k) with its `NatTrans.CommShift` instance, and the theorem
`cmHarrisGeometricAssociatedCoefficientSourceDerivedTrivialization_hom_app_Q_obj`
with its `@[reassoc]` variant. It also defines the two derived objects of the
Harris coefficient diagram in degree d and their comparisons
`cmHarrisGeometricAssociatedCoefficientSourceDerivedObjectIso` and
`cmHarrisGeometricConstantCoefficientSourceDerivedObjectIso`.

For an arrow `f : k ⟶ l` it gives the additive, finite-limit-preserving and
finite-colimit-preserving instances of the ordinary restriction and
reindexing functors, the derived functors
`cmHarrisGeometricCoefficientSourceRestrictionDerivedFunctor` and
`cmHarrisGeometricCoefficientSourceReindexDerivedFunctor` (DP_f and DQ_f) with
their shift and triangulation instances, and the derived source changes
`cmHarrisGeometricAssociatedCoefficientSourceDerivedChangeIso` and
`cmHarrisGeometricConstantCoefficientSourceDerivedChangeIso` (da_f and dc_f)
with the `NatTrans.CommShift` instances of their forward maps.

Each definition specializes the generic construction named on the main page.
The source-change definitions come after the fixed-source definitions in this
one module. Lean therefore abstracts the instance proofs nested in their values
into the same generated `_proof_n` constants of the fixed-source definitions.
