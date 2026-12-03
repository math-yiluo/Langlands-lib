import Langlands.MathlibBase
import WeilConjectures.SixFunctors.Integral.BaseChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.FieldExtension
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.IntegralModelAmbient

/-! # Pro-étale derived base change along an integral morphism -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.ProEtale

open AlgebraicGeometry.ProEtale Scheme

section EtaleOrigin

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [IsIntegralHom f]

/-- Derived pro-étale base change along an integral morphism holds on bounded-below complexes
of étale origin. -/
theorem isIso_derivedBaseChangeMap_app_of_isIntegralHom (Λ : Type (u + 1)) [CommRing Λ]
    (sq : IsPullback g' f' f g)
    (K : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (hK : AlgebraicGeometry.ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X K) :
    IsIso ((AlgebraicGeometry.ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app K) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hK
  let L' : _root_.DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) := ⟨L, hL⟩
  let e' : (comparisonUpperStar (ModuleCat.{u + 1} Λ) X).mapDerivedCategory.obj
      (_root_.DerivedCategory.Plus.ι.obj L') ≅ K := e
  apply (NatTrans.isIso_app_iff_of_iso _ e').mp
  have : IsIntegralHom f' := MorphismProperty.of_isPullback sq inferInstance
  have hEt : IsIso (Etale.baseChange (ModuleCat.{u + 1} Λ) sq.toCommSq) := by
    rw [Etale.baseChange_eq_derivedBaseChangeMapPlus]
    exact Etale.isIso_derivedBaseChangeMapPlus_of_isIntegralHom Λ sq
  let eSrc := (AlgebraicGeometry.ProEtale.baseChangeSourceComparisonIso f g Λ).app L'
  let eTgt := (AlgebraicGeometry.ProEtale.baseChangeTargetComparisonIso g' f' Λ).app L'
  have he := AlgebraicGeometry.ProEtale.comparison_derivedBaseChangeMap Λ sq L'
  let F := _root_.DerivedCategory.Plus.ι ⋙ (comparisonUpperStar (ModuleCat.{u + 1} Λ) Y').mapDerivedCategory
  have hPro : IsIso (F.map ((Etale.baseChange (ModuleCat.{u + 1} Λ) sq.toCommSq).app L')) :=
    inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Arrow.isoMk eSrc eTgt he.symm)).1 hPro

end EtaleOrigin

section Condensed

open AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [IsIntegralHom f] [IsNoetherian X]
  [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Y'] [QuasiSeparatedSpace Y']

variable (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev ShMod (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    (T : Scheme.{u}) := Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T)

set_option maxHeartbeats 400000 in
omit [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Y'] [QuasiSeparatedSpace Y'] in
private theorem isIso_reduction_map_integralBaseChange
    (sq : IsPullback g' f' f g) (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
    [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
    (K : _root_.DerivedCategory (ShMod (Profinite.padicIntegersRingObj ℓ E) X))
    (hK : boundedConstructible _ K) :
    IsIso ((derivedReduction Y' ℓ E).map
      ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K)) := by
  have : IsIntegralHom f' := MorphismProperty.of_isPullback sq inferInstance
  have hKred := boundedConstructible_derivedReduction_obj X ℓ E K hK
  have hOrigin : AlgebraicGeometry.ProEtale.DerivedCategory.plusEtaleOrigin
      (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) X ((derivedReduction X ℓ E).obj K) := by
    obtain ⟨L, hL, ⟨e⟩⟩ := hKred
    exact ⟨L, hL.1.1, ⟨e⟩⟩
  have hFin := isIso_derivedBaseChangeMap_app_of_isIntegralHom (ResidueFieldCoeff.{u} ℓ E) sq _ hOrigin
  let n := hK.1.1.choose
  have : K.IsGE n := hK.1.1.choose_spec
  unfold AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap
  have he := (nonempty_arrowIso_derivedReduction_map_exchangeRight ℓ E sq.toCommSq K n).some
  have key := isIso_of_nonempty_arrowIso_map (𝟭 _) hFin ⟨he.symm⟩
  exact_mod_proofs key

set_option maxHeartbeats 400000 in
/-- Derived base change along an integral morphism for bounded constructible complexes of
condensed modules over the integers of a finite `ℓ`-adic extension. -/
theorem isIso_baseChangeMap_app_padicIntegers_of_isIntegralHom
    (sq : IsPullback g' f' f g) (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
    [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
    (K : _root_.DerivedCategory (ShMod (Profinite.padicIntegersRingObj ℓ E) X))
    (hK : boundedConstructible _ K) :
    IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K) := by
  let A := Profinite.padicIntegersRingObj ℓ E
  have hcomp : derivedCompleteIntegers ℓ E X K := derivedCompleteIntegers_of_boundedConstructible hK
  have hsrc : derivedCompleteIntegers ℓ E Y' ((R((f)_*⟦A⟧) ⋙ L((g)^*⟦A⟧)).obj K) :=
    derivedCompleteIntegers_leftDerivedUpperStar_obj g
      (derivedCompleteIntegers_rightDerivedLowerStar_obj f hcomp)
  have htgt : derivedCompleteIntegers ℓ E Y' ((L((g')^*⟦A⟧) ⋙ R((f')_*⟦A⟧)).obj K) :=
    derivedCompleteIntegers_rightDerivedLowerStar_obj f'
      (derivedCompleteIntegers_leftDerivedUpperStar_obj g' hcomp)
  exact isIso_of_derivedCompleteIntegers_of_isIso_derivedReduction_map
    ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K)
      hsrc htgt (isIso_reduction_map_integralBaseChange ℓ sq E K hK)

/-- The derived base change map for the square is invertible on bounded constructible
complexes of condensed `ℚ̄_ℓ`-modules. -/
def CondensedIntegralBaseChange (sq : IsPullback g' f' f g) : Prop :=
  ∀ (K : _root_.DerivedCategory (ShMod (Profinite.padicAlgClRingObj ℓ) X)),
    boundedConstructible _ K →
      IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) sq.toCommSq).app K)

set_option maxHeartbeats 600000 in
/-- Derived base change along an integral morphism for bounded constructible complexes with
condensed `ℚ̄_ℓ` coefficients. -/
theorem isIso_baseChangeMap_app_padicAlgCl_of_isIntegralHom (sq : IsPullback g' f' f g)
    (K : _root_.DerivedCategory (ShMod (Profinite.padicAlgClRingObj ℓ) X))
    (hK : boundedConstructible _ K) :
    IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) sq.toCommSq).app K) := by
  have : IsIntegralHom f' := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨E, K₀, n, -, hGE, hK₀, ⟨e⟩⟩ := exists_derivedCompleteIntegers_iso_integralModel ℓ hK
  have := hGE
  have h := isIso_baseChangeMap_app_padicIntegers_of_isIntegralHom ℓ sq E.1 K₀ hK₀
  exact isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral ℓ sq.toCommSq E K₀ n h e

end Condensed

end Langlands.ProEtale
