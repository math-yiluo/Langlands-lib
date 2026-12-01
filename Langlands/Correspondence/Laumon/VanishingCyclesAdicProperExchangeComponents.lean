import Langlands.Correspondence.Laumon.NoetherianProperBaseChange
import Langlands.Correspondence.Laumon.StrictChartNoetherian
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences

/-!
# The prescribed components of the `ℓ`-adic proper exchange of vanishing cycles are invertible

Let `R^nr` be a discrete valuation ring, and let `φ` be a morphism of the nearby-cycles models of
two strict charts, locally of finite type and quasi-compact over the strict target trait, over a
proper morphism `a : X₁^nr ⟶ X₂^nr` with `φ.total = a`, a cartesian special-fibre square and a
cartesian square of generic identifications. The two prescribed components of a proper exchange
of vanishing-cycles triangles are the mate `β` of the pullback square comparison of the
special-fibre square (the base change morphism `Li₂^* Ra_* ⟶ Ra'_* Li₁^*`) and the pushforward
exchange `χ` of nearby cycles. This module proves that both are invertible:

- at every bounded constructible `𝒪_L`-complex (`isIso_properExchange_components_padicIntegers`);
- at every complex isomorphic to the rationalization `ℚ̄_ℓ ⊗ (L ⊗ K₀)` of a bounded constructible
  `𝒪_L`-complex `K₀` (`isIso_properExchange_components_padicAlgCl_rationalization`);
- at every bounded constructible `ℚ̄_ℓ`-complex (`isIso_properExchange_components_padicAlgCl`).

The charts and their special fibres and geometric generic fibres are noetherian
(`Langlands.Correspondence.Laumon.StrictChartNoetherian`), so the proper base change theorems of
`Langlands.Correspondence.Laumon.NoetherianProperBaseChange` apply to `β` and to `χ`. The
theorems `mateEquivAppIsIso_pullbackSquareComparison_padicIntegers` and
`mateEquivAppIsIso_pullbackSquareComparison_padicAlgCl` identify `β` with weil-conjectures'
`baseChangeMap` for the coefficient rings `𝒪_E` and `ℚ̄_ℓ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

section Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Mate

variable {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- `mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap` with coefficients `𝒪_E`.
-/
theorem mateEquivAppIsIso_pullbackSquareComparison_padicIntegers (E : FiniteIntermediateField ℓ)
    (sq : CommSq g' p' p g)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (h : IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E.1) sq).app K)) :
    MateEquivAppIsIso
      (derivedUpperStarLowerStarAdjunction (Profinite.padicIntegersRingObj ℓ E.1) p)
      (derivedUpperStarLowerStarAdjunction (Profinite.padicIntegersRingObj ℓ E.1) p')
      (pullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E.1) sq).hom K := by
  have h' := mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap _ sq K
    (by cast_proofs h)
  cast_proofs h'

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- `mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap` with coefficients `ℚ̄_ℓ`.
-/
theorem mateEquivAppIsIso_pullbackSquareComparison_padicAlgCl (sq : CommSq g' p' p g)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)))
    (h : IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) sq).app K)) :
    MateEquivAppIsIso (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) p)
      (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) p')
      (pullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) sq).hom K := by
  have h' := mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap _ sq K
    (by cast_proofs h)
  cast_proofs h'

end Mate

attribute [local instance] isNoetherian_strictChart isNoetherian_strictChartSpecial
  isNoetherian_traitNearbyModel_total isNoetherian_traitNearbyModel_generic

variable {k : Type u} [Field k] [IsDiscreteValuationRing (endStrictRing k)]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {ι₁ : A₁ →+* endStrictRing k}
  {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A₁)}
  {f₂ : X₂ ⟶ Spec (.of A₂)}
  [LocallyOfFiniteType (strictChartStructure ι₁ f₁)] [QuasiCompact (strictChartStructure ι₁ f₁)]
  [LocallyOfFiniteType (strictChartStructure ι₂ f₂)] [QuasiCompact (strictChartStructure ι₂ f₂)]
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂} [IsProper a]
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
  {φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a'}

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **The first two components of the integral proper exchange are invertible**: for a proper
morphism of strict charts of finite type over the strict target with cartesian special and generic
squares, the base change morphism of the special-fibre square and the pushforward exchange of
nearby cycles are isomorphisms at every bounded constructible `𝒪_L`-complex. -/
theorem isIso_properExchange_components_padicIntegers (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (L : FiniteIntermediateField ℓ)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) (strictChart ι₁ f₁))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1)
      (strictChart ι₁ f₁)) K) :
    IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction
        (Profinite.padicIntegersRingObj ℓ L.1) a)
        (derivedUpperStarLowerStarAdjunction (Profinite.padicIntegersRingObj ℓ L.1) a')
        (pullbackSquareComparison (Profinite.padicIntegersRingObj ℓ L.1) hi.toCommSq).hom).app
          K) ∧
      IsIso ((φ.pushforwardExchange (Profinite.padicIntegersRingObj ℓ L.1)).app K) := by
  have : IsProper φ.total := by rw [hφ]; exact ‹IsProper a›
  have hi' : IsPullback (traitNearbyModel ι₁ f₁).i a' φ.total (traitNearbyModel ι₂ f₂).i := by
    rw [hφ]; exact hi
  have h₁ : IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ L.1) hi.toCommSq).app K) := by
    have : @IsProper (traitNearbyModel ι₁ f₁).total (strictChart ι₂ f₂) a := ‹IsProper a›
    exact isIso_baseChangeMap_app_of_isProper_of_boundedConstructible ℓ L hi K hK
  have h₁' := mateEquivAppIsIso_pullbackSquareComparison_padicIntegers ℓ L hi.toCommSq K h₁
  have h₁'' : MateEquivAppIsIso (derivedUpperStarLowerStarAdjunction
        (Profinite.padicIntegersRingObj ℓ L.1) a)
        (derivedUpperStarLowerStarAdjunction (Profinite.padicIntegersRingObj ℓ L.1) a')
        (pullbackSquareComparison (Profinite.padicIntegersRingObj ℓ L.1) hi.toCommSq).hom K :=
    h₁'
  exact ⟨h₁'', φ.isIso_pushforwardExchange_app_of_boundedConstructible ℓ L hi' hε K hK⟩

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **The first two components of the rational proper exchange are invertible at
rationalizations**: under the hypotheses of `isIso_properExchange_components_padicIntegers`, the
base change morphism of the special-fibre square and the pushforward exchange of nearby cycles
with coefficients `ℚ̄_ℓ` are isomorphisms at every complex isomorphic to the rationalization
`ℚ̄_ℓ ⊗ (L ⊗ K₀)` of a bounded constructible `𝒪_L`-complex `K₀`. -/
theorem isIso_properExchange_components_padicAlgCl_rationalization (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (L : FiniteIntermediateField ℓ)
    (K₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) (strictChart ι₁ f₁))))
    (hK₀ : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1)
      (strictChart ι₁ f₁)) K₀)
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι₁ f₁)))}
    (e : (L(Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L)
        (strictChart ι₁ f₁)))).obj ((L(Mod.extendScalars (coefficientMap
          (padicIntegersRingObjToContinuousMapRingObj ℓ L) (strictChart ι₁ f₁)))).obj K₀) ≅ K) :
    IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a)
        (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a')
        (pullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) hi.toCommSq).hom).app K) ∧
      IsIso ((φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K) := by
  have : IsProper φ.total := by rw [hφ]; exact ‹IsProper a›
  have hi' : IsPullback (traitNearbyModel ι₁ f₁).i a' φ.total (traitNearbyModel ι₂ f₂).i := by
    rw [hφ]; exact hi
  have h₁ : IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) hi.toCommSq).app K) := by
    have : @IsProper (traitNearbyModel ι₁ f₁).total (strictChart ι₂ f₂) a := ‹IsProper a›
    exact isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper ℓ L hi K₀ hK₀ e
  have h₁' := mateEquivAppIsIso_pullbackSquareComparison_padicAlgCl ℓ hi.toCommSq K h₁
  have h₁'' : MateEquivAppIsIso
        (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a)
        (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a')
        (pullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) hi.toCommSq).hom K :=
    h₁'
  exact ⟨h₁'', φ.isIso_pushforwardExchange_app_padicAlgCl_rationalization ℓ L hi' hε K₀ hK₀ e⟩

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- **The first two components of the rational proper exchange are invertible**: under the
hypotheses of `isIso_properExchange_components_padicIntegers`, the base change morphism of the
special-fibre square and the pushforward exchange of nearby cycles with coefficients `ℚ̄_ℓ` are
isomorphisms at every bounded constructible `ℚ̄_ℓ`-complex. -/
theorem isIso_properExchange_components_padicAlgCl (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι₁ f₁))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (strictChart ι₁ f₁)) K) :
    IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a)
        (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a')
        (pullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) hi.toCommSq).hom).app K) ∧
      IsIso ((φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K) := by
  obtain ⟨L, K₀, ⟨e⟩⟩ := exists_padicAlgCl_iso_integralModel_obj ℓ (strictChart ι₁ f₁) K hK
  exact isIso_properExchange_components_padicAlgCl_rationalization ℓ hφ hi hε L K₀.obj
    K₀.property e

end Adic

end Langlands.Henniart.Laumon
