# Proper base change and proper exchange of nearby cycles on noetherian schemes

Module `Langlands.Correspondence.Laumon.NoetherianProperBaseChange`, namespace
`AlgebraicGeometry.ProEtale.CondensedRing`. The module is general: it concerns arbitrary
cartesian squares of noetherian schemes and arbitrary morphisms of nearby-cycles models, with no
reference to strict charts.

## Notation

`ℓ` is a prime and `E` a finite extension of `ℚ_ℓ` in `ℚ̄_ℓ`
(`PadicAlgCl.FiniteIntermediateField ℓ`). The coefficient rings are `𝒪_E`
(`Profinite.padicIntegersRingObj ℓ E.1`), `E` (`Profinite.continuousMapRingObj E.1`) and `ℚ̄_ℓ`
(`Profinite.padicAlgClRingObj ℓ`). For a complex `K₀` of `𝒪_E`-modules, its rationalization
`ℚ̄_ℓ ⊗ (E ⊗ K₀)` is the image of `K₀` under the derived extensions of scalars along
`padicIntegersRingObjToContinuousMapRingObj ℓ E : 𝒪_E ⟶ E` and then along
`Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E : E ⟶ ℚ̄_ℓ`. `boundedConstructible` is the
weil-conjectures predicate of bounded constructible complexes. `baseChangeMap Λ sq` is the base
change morphism `Lg^* Rp_* ⟶ Rp'_* Lg'^*` of a commutative square `g' ≫ p = p' ≫ g` with
coefficients `Λ`.

For a morphism `φ : M.Hom N f f'` of nearby-cycles models (weil-conjectures'
`NearbyCyclesModel.Hom`), `M.j`, `M.i`, `M.ε` are the generic inclusion, the special-fibre
inclusion and the generic identification of `M`. `φ.total` and `φ.generic` are the maps of total
spaces and of geometric generic fibres, and `φ.commSq_i` is the square of special fibres.
`φ.pushforwardExchange Λ` is the pushforward exchange
`Li_N^* Rj_{N*} Lε_N^* Rf_* ⟶ Rf'_* Li_M^* Rj_{M*} Lε_M^*` of nearby cycles.

## Statements

Proper base change. Let `g' ≫ p = p' ≫ g` be a cartesian square (`IsPullback g' p' p g`) of
noetherian schemes with `p` proper.

- `isIso_baseChangeMap_app_of_isProper_of_boundedConstructible`: `baseChangeMap 𝒪_E` is invertible
  at every bounded constructible `𝒪_E`-complex.
- `isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper`: `baseChangeMap ℚ̄_ℓ` is
  invertible at every complex `K` given with an isomorphism `ℚ̄_ℓ ⊗ (E ⊗ K₀) ≅ K`, for a bounded
  constructible `𝒪_E`-complex `K₀`.
- `isIso_baseChangeMap_app_padicAlgCl_of_isProper_of_boundedConstructible`: `baseChangeMap ℚ̄_ℓ`
  is invertible at every bounded constructible `ℚ̄_ℓ`-complex.

Nearby cycles. Let `φ : M.Hom N f f'` be a morphism of nearby-cycles models over `f : X ⟶ Y`
and `f' : X' ⟶ Y'`. Assume the following: `X`, `Y`, `X'`, `Y'`, the total spaces and the
geometric generic fibres of `M` and `N` are noetherian; `f` and `φ.total` are proper; `M.j` is
quasi-compact and quasi-separated; the square of special fibres
`IsPullback M.i f' φ.total N.i` (`hi`) and the square of generic identifications
`IsPullback M.ε φ.generic f N.ε` (`hε`) are cartesian. Each theorem below omits the hypotheses it
does not use.

- `NearbyCyclesModel.Hom.isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible`:
  for a bounded constructible `𝒪_E`-complex `L₀` on the geometric generic fibre of `M`, the base
  change morphism of `φ.commSq_i` with coefficients `𝒪_E` is invertible at `RM.j_* L₀`. Of the
  two squares, only `hi` is used.
- `NearbyCyclesModel.Hom.isIso_baseChangeMap_commSq_i_app_lowerStar_padicAlgCl`: the same with
  coefficients `ℚ̄_ℓ` at `RM.j_* L`, for `L` given with an isomorphism `ℚ̄_ℓ ⊗ (E ⊗ L₀) ≅ L`.
- `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_boundedConstructible`:
  `φ.pushforwardExchange 𝒪_E` is invertible at every bounded constructible `𝒪_E`-complex on `X`.
- `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_padicAlgCl_rationalization`:
  `φ.pushforwardExchange ℚ̄_ℓ` is invertible at every `K` given with an isomorphism
  `ℚ̄_ℓ ⊗ (E ⊗ K₀) ≅ K`, for a bounded constructible `𝒪_E`-complex `K₀`.
- `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_padicAlgCl_of_boundedConstructible`:
  `φ.pushforwardExchange ℚ̄_ℓ` is invertible at every bounded constructible `ℚ̄_ℓ`-complex on `X`.

## Proofs

`isIso_baseChangeMap_app_of_isProper_of_boundedConstructible`. A bounded constructible complex
`R` is bounded below, by the first clause of `boundedConstructible`. On a noetherian scheme it is
derived complete (`ProEtale.derivedCompleteIntegers_of_boundedConstructible`). Its first derived
reduction is bounded constructible (`boundedConstructible_derivedReduction_obj`), hence of étale
origin. Noetherian schemes are quasi-compact and quasi-separated, so
`isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers`
(`Langlands.Correspondence.Laumon.DerivedCompleteProperBaseChange`) applies.

`isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper`. `p'` is proper, as a base change
of `p`. weil-conjectures' `isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral`
(`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeAmbient`) transports an
invertible integral base change morphism at a bounded below `K₀` to the rational one at any `K`
isomorphic to `ℚ̄_ℓ ⊗ (E ⊗ K₀)`, for quasi-compact quasi-separated `p` and `p'`. The integral
base change morphism is invertible by the previous theorem.

`isIso_baseChangeMap_app_padicAlgCl_of_isProper_of_boundedConstructible`. On a noetherian scheme
every bounded constructible `ℚ̄_ℓ`-complex is isomorphic to the rationalization of a bounded
constructible `𝒪_E`-complex, for some `E` (`exists_padicAlgCl_iso_integralModel_obj`, same
weil-conjectures module). Then apply the previous theorem.

`isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible`. Let `L₀` be bounded below
in degrees `≥ n`. Then `RM.j_* L₀` is bounded below in degrees `≥ n`
(`Functor.isGE_rightDerivedFunctor_obj`). It is derived complete, since `L₀` is and `Rj_*`
preserves derived completeness (`derivedCompleteIntegers_rightDerivedLowerStar_obj`). Its first
derived reduction is of étale origin
(`plusEtaleOrigin_derivedReduction_rightDerivedLowerStar_obj`,
`SixFunctors.ProEtale.ModuleObject.ReductionLowerStarEtaleOrigin`, for quasi-compact
quasi-separated `j`). Then apply `isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers`
to `hi`.

`isIso_baseChangeMap_commSq_i_app_lowerStar_padicAlgCl`. `RM.j_*` commutes with the two
rationalizations at bounded below complexes:
`isIso_derivedPushHom_app_padicIntegers_of_isGE`
(`SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso`) and
`isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
(`SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite`). With `RM.j_*` of the given
isomorphism, they give `ℚ̄_ℓ ⊗ (E ⊗ RM.j_* L₀) ≅ RM.j_* L`. The integral base change morphism at
`RM.j_* L₀` is invertible by the previous theorem. `isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral`
transports it, since `f'` is proper as a base change of `φ.total`.

The three pushforward-exchange theorems use weil-conjectures'
`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isIso_baseChangeMap`
(`SixFunctors.NearbyCycles.ProperExchange`). The pushforward exchange is invertible at `K` when
two base change morphisms are invertible: that of the generic square `hε` at `K`, and that of
the square of special fibres at `RM.j_* LM.ε^* K`.

- Integral case. The first is invertible by the first theorem. For the second, `LM.ε^* K` is
  bounded constructible (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`,
  `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar`), so
  `isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible` applies.
- Rational case at a rationalization. The first is invertible by the second theorem. For the
  second, `LM.ε^*` commutes with every change of coefficients
  (`derivedUpperStarExtendScalarsIso`, `SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull`).
  With the given isomorphism, this gives `ℚ̄_ℓ ⊗ (E ⊗ LM.ε^* K₀) ≅ LM.ε^* K`. So
  `isIso_baseChangeMap_commSq_i_app_lowerStar_padicAlgCl` applies at `L₀ = LM.ε^* K₀`.
- Bounded constructible `ℚ̄_ℓ`-complexes. Choose an integral model with
  `exists_padicAlgCl_iso_integralModel_obj`, as above.

## Elaboration

The module gives the weil-conjectures instance `HasDerivedCategory.ofIsGrothendieckAbelian` local
priority 20000, as `Langlands.Correspondence.Laumon.DerivedCompleteProperBaseChange` does. The
outputs of the weil-conjectures theorems differ from the statements here only in proofs of
instances. These proofs are closed with weil-conjectures' tactics `exact_mod_proofs` and
`cast_proofs` (`WeilConjectures.Tactic.ExactModProofs`) rather than `exact`, because with `exact`
the kernel check of these proofs did not finish.

## Provenance

These are the proper base change theorem (SGA 4½, *Arcata*, IV, "Théorème de changement de base
pour un morphisme propre") for `ℓ`-adic coefficients on the pro-étale site, and its consequence
for nearby cycles. The consequence for nearby cycles is the comparison (2.1.7.1) of SGA 7 XIII,
p. 101, for a proper morphism. The proofs assemble theorems of weil-conjectures at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. For each theorem of this module, `#print axioms`
reports `[propext, Classical.choice, Quot.sound]`.
