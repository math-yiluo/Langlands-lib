# Adic and `λ`-adic compactly supported analytic cohomology over scaled CM levels

This module takes the published functor `cmHarrisScaledAnalyticCompactComplexTower`, which sends a scaled CM level to the inverse diagram, over the torsion stages, of compactly supported complexes on its analytic level. In a fixed degree it forms the cohomology of every stage, the limit over the stages, and the extension of scalars of that limit to the completion `K_λ` of the coefficient field at a place `λ` above `p`. Each of the three is a functor of the scaled level.

All declarations are in namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

## Setting

The binders are those of the published `Langlands.Shimura.PEL.HarrisTaylorCMScaledAnalyticCompactComplex`: the normalized Harris CM datum `E`, `F`, `A`, `D`, `L`, `τ₀`, `C`; the named moduli statements `preservation` through `htor`, taken as explicit hypotheses; a proof `q` of `CMRepresentabilityStatement`, which says that at every small CM level the CM moduli presheaf is represented by a smooth `F`-scheme with a closed immersion into projective space (`IsHProjective`); a complete nontrivially normed ultrametric field `kLocal` with an `F`-algebra structure; proofs `existence` and `geometry` of `RelativeDualSchemeExistenceStatement` and `RelativeDualSchemeGeometryStatement` and the geometric coarse rigidity `hRigid` at every small level, which the Library theorems `relativeDualSchemeExistence`, `relativeDualSchemeGeometry` and `cmSmallLevelRigidity` supply; `[Module.Finite ℚ A]`; a number field `K`, a finite place `p` of `ℚ`, and a finite-dimensional `K`-vector space `W` with an algebraic representation `ρ` of `D.rationalInvolution.baseChange K`. Every declaration below takes all of these except `harrisLiftedCoefficientComponentMap`, which takes only `K` (implicit), `p` and `l`. This module does not prove `CMRepresentabilityStatement` or the moduli statements.

Write `R = HarrisCoefficientIntegers K p`, the product `∏_{λ | p} O_{K,λ}` of the valuation rings at the places of `K` above `p`. The complexes have coefficients in the universe lift `ULift.{1, 0} R`, whose carrier is in universe one, and the cohomology modules are objects of `ModuleCat.{1} (ULift.{1, 0} R)`. The cohomology declarations take an instance argument `HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))` for a universe `w`. For a scaled level `X`, `U` is its level `X.level`, `X_U^an` is the analytic level of `U` over `kLocal`, and `W_k` is the stage-`k` sheaf of the published `cmHarrisScaledCoefficientDiagram` at `X`, the stage-`k` Harris coefficient sheaf of the level `U`.

From `Langlands.Shimura.PEL.HarrisTaylorCMScaledAnalyticCompactComplex` the module uses:

- `CMScaledLevel D ρ p`, the category of scaled levels: pairs of a small CM level and a natural number, whose morphisms are transporters for which the difference of the numbers is an admissible exponent for the Harris lattices;
- `cmHarrisScaledAnalyticCompactComplex ... X : ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} (ULift R))`, the inverse diagram of bounded-below compactly supported complexes on `X_U^an` of the lifted analytic pullbacks of the stage sheaves `W_k`;
- `cmHarrisScaledAnalyticCompactComplexTower ... : (CMScaledLevel D ρ p)ᵒᵖ ⥤ ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} (ULift R))`, whose value on a morphism `X ⟶ Y` of scaled levels is the map from the diagram at `Y` to the diagram at `X` given by derived proper restriction along the analytified finite étale transporter, followed at every stage by the scaled coefficient transport.

From `Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdicRepresentation` it uses `harrisCoefficientComponentMap K p l : R →+* FiniteCompletion K l.1`, the projection to the `λ`-component `O_{K,λ}` followed by its inclusion into the completion `K_λ = FiniteCompletion K l.1`, for `l : FinitePlacesAbove K p`. From Mathlib it uses `DerivedCategory.Plus.homologyFunctor C n`, the degree-`n` homology of a bounded-below object of the derived category, the limit functor `lim`, and `ModuleCat.extendScalars`.

## Definitions

Below `...` abbreviates `D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ`. The degree `degree : ℕ` is cast to `ℤ` for the homology functor.

- `cmHarrisScaledAnalyticCompactCohomologyStages ... degree : (CMScaledLevel D ρ p)ᵒᵖ ⥤ ℕᵒᵖ ⥤ ModuleCat.{1} (ULift R)` is `cmHarrisScaledAnalyticCompactComplexTower ...` followed, through `Functor.whiskeringRight ℕᵒᵖ`, by `DerivedCategory.Plus.homologyFunctor _ (degree : ℤ)`. At a scaled level `X` and a stage `k` it is the compactly supported analytic cohomology `H^d_c(X_U^an, W_k)` in degree `d = degree`; the stage transitions and the maps of scaled levels are the homology of those of the complexes.
- `cmHarrisScaledAnalyticCompactCohomologyStages_obj` (`rfl`): the value at `X` and `k` is the degree-`d` homology of `(cmHarrisScaledAnalyticCompactComplex ... X.unop).obj k`.
- `cmHarrisScaledAnalyticAdicCompactCohomology ... degree : (CMScaledLevel D ρ p)ᵒᵖ ⥤ ModuleCat.{1} (ULift R)` is the stage functor followed by `lim`. At a scaled level `X` it is the limit `lim_k H^d_c(X_U^an, W_k)` over the stages, an `ULift R`-module, and a morphism of scaled levels goes to the induced map of limits. It is the limit of the torsion cohomology, not the cohomology of a limit of sheaves or complexes.
- `cmHarrisScaledAnalyticAdicCompactCohomology_obj` (`rfl`): the value at `X` is `limit` of the stage functor at `X`.
- `harrisLiftedCoefficientComponentMap p l : ULift.{1, 0} R →+* FiniteCompletion K l.1` is `harrisCoefficientComponentMap K p l` composed with `ULift.ringEquiv`: the ring map from the lifted coefficient ring to `K_λ` through the `λ`-component.
- `cmHarrisScaledAnalyticLambdaCompactCohomology ... l degree : (CMScaledLevel D ρ p)ᵒᵖ ⥤ ModuleCat.{1} (FiniteCompletion K l.1)` is the torsion-limit functor followed by `ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)`. At `X` it is `K_λ ⊗_{ULift R} lim_k H^d_c(X_U^an, W_k)`, a `K_λ`-module with carrier in universe one, and a morphism goes to `K_λ ⊗` the map of limits.
- `cmHarrisScaledAnalyticLambdaCompactCohomology_obj` (`rfl`): the value at `X` is the extension of scalars of the torsion limit at `X`.

The scaled transport maps are integral and include multiplication by powers of the coefficient prime. Extension of scalars to the field `K_λ` makes these powers invertible but does not divide by them: a morphism of scaled levels acts through the scaled lattice maps, without normalization.

## Scope

The cohomology is that of the analytic levels over `kLocal`; the module attaches no Galois or Weil group action. It does not construct a functor on small levels or an action of the finite adelic group, and it states no comparison with the algebraic cohomology of the CM schemes (for instance through Berkovich's comparison theorem for cohomology with compact support), with the published `cmHarrisScaledLambdaCohomology` of the geometric fibres, or between the limit of the torsion cohomology and the cohomology of a limit. No finiteness or Mittag-Leffler property of the stage cohomology is stated. No statement of Harris is formalized.

## Lean notes

The module sets `maxHeartbeats` to 1,600,000 for the whole file, `autoImplicit false`, and the options `backward.isDefEq.respectTransparency false`, `backward.isDefEq.respectTransparency.types false` and `backward.defeqAttrib.useBackward true`, as the module of the complexes does. Local notations abbreviate the coefficient ring, the tower of complexes, the stage functor and the torsion-limit functor.

## Sources

Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §4, printed p. 311, lets the finite reductions `ℒ_m` of the stable lattice `ℒ` of §3 vary: their inverse system defines the lisse `ℓ`-adic sheaf `W̃ = lim ℒ̃_m ⊗ L_ℓ`. The local analytic setting is that of (4.3), printed p. 309. Milne, *Étale cohomology* (1980), Chapter V, §1, printed p. 164, defines the cohomology of an `ℓ`-adic sheaf `F = (F_n)` as `H^r(X, F) = lim_n H^r(X, F_n)`, notes that it differs in general from `H^r(X, lim_n F_n)`, and passes to vector spaces by `F ⊗ Q_ℓ`; printed p. 165 extends this to the integers of a finite extension of `Q_ℓ`. The compactly supported cohomology is the cohomology of the complexes of the published module, the right derived functors of sections with compact support of Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §5.1, pp. 96–98.

## Provenance

This module is a derived construction. It applies Milne's definition of `ℓ`-adic cohomology as the limit of the torsion cohomology, and the passage to `λ`-adic coefficients, to the compactly supported analytic complexes of Harris's coefficient systems over scaled levels. The scaled levels, the coefficient diagram and the complexes are the Library's; the packaging as functors of the scaled level is internal to the Library. `harrisLiftedCoefficientComponentMap` is a helper: the published component map on the universe lift of the coefficient ring.
