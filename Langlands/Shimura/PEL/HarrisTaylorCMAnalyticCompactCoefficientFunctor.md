# Additive compact complexes of analytic CM coefficients

The compact-support complex of the analytic pullback of a module sheaf on a represented CM level is functorial and additive in the sheaf. Postcomposition with this functor acts on inverse systems of sheaves and their natural transformations. Its value at a system is the diagram of compact complexes `cmFieldAnalyticCompactComplexOf`.

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

## Additivity of analytic pullback

The instance `analyticCoefficientPullback_additive` takes a complete nontrivially normed ultrametric field `k` in universe zero, a separated locally finite type scheme `X` over `k`, a morphism `p` from its underlying scheme to `S : Scheme.{0}`, a proof `hSmall` of `StrongEtaleSmallIndexComparisonStatement.{0}` and a commutative ring `R` in universe zero. The functor goes from small étale sheaves of `ModuleCat.{0} R` on `S` to analytic étale sheaves of `ModuleCat.{1} R` on the localized analytification of `X`. The algebraic inverse image is additive by `EtaleInverseImageLinear`. The module universe lift and the restriction and direct image for the separated étale subsite act additively on sections. The analytic inverse image is additive by the adjunction with the analytic direct image.

## Compact complexes and inverse systems

The CM-specific declarations use the setting of [HarrisTaylorCMAnalyticCoefficientCohomology](HarrisTaylorCMAnalyticCoefficientCohomology.md). They take the normalized CM datum, the signature charts, the explicit CM moduli premises, a proof of `CMRepresentabilityStatement` supplying smooth `IsHProjective` representing schemes at every small level, a complete nontrivially normed ultrametric field `kLocal` with an `F`-algebra structure, a small level `U`, and the strong étale small-index comparison hypothesis. The coefficient ring `R` is in universe zero. These declarations take an instance `HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))`. The complex has coefficients in the lifted ring in universe one.

- `cmFieldAnalyticCompactCoefficientFunctor` sends a small étale sheaf of `ModuleCat.{0} R` on the represented scheme at `U` to an object of `DerivedCategory.Plus (ModuleCat.{1} (ULift R))`. It composes `cmFieldAnalyticCoefficientPullback`, restriction of scalars through `etaleCoefficientULift`, and `etaleCompactComplex` on the analytic level with its chosen common point field in universe one.
- The compact coefficient functor is additive. Restriction of scalars is additive on sections. The compact sections functor is additive, and its bounded-below derived complex is formed by composing the additive degree-zero embedding with the right derived functor, which is additive by Mathlib's triangulated functor instance.
- `cmFieldAnalyticCompactComplexOfFunctor` applies the compact coefficient functor to every object and map of an inverse diagram indexed by `ℕᵒᵖ`. Its action on a natural transformation is the compact coefficient functor applied to each component. This postcomposition functor is additive. The lemma `cmFieldAnalyticCompactComplexOfFunctor_obj` identifies its value with `cmFieldAnalyticCompactComplexOf` by definitional equality.

## Provenance

The compact sections and their derived functors come from the analytic étale cohomology construction in Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §5.1, pp. 96–98. The module gives the additive functor on algebraic sheaves and their systems by composing the Library's analytic coefficient pullback and compact-section complex and using Mathlib's functor-category and derived-category operations.
