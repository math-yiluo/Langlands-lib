import Langlands.Correspondence.Laumon.NearbyCyclesReductionProof
import Langlands.Correspondence.Laumon.NearbyCyclesRationalizationProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl

/-!
# Vanishing of `ℓ`-adic nearby cycles from the residue field

Let `B₀` be a bounded below, derived complete complex of `𝒪_E`-module objects on `X_proét`, for
a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ`. If the nearby cycles of its reduction modulo the
maximal ideal vanish on an open `V` of the special fibre of the strict chart, then so do the
nearby cycles of its rationalization `ℚ̄_ℓ ⊗ E ⊗ B₀`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (ℓ : ℕ) [Fact ℓ.Prime]
  (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The derived extension of scalars along a flat coefficient change preserves zero objects. -/
lemma isZero_leftDerivedFunctor_extendScalars_obj
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {Y : Scheme.{u}}
    [PreservesFiniteLimits (Mod.extendScalars (coefficientMap a Y))]
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))} (hK : IsZero K) :
    IsZero ((L(Mod.extendScalars (coefficientMap a Y))).obj K) :=
  ((Mod.extendScalars (coefficientMap a Y)).mapDerivedCategory.map_isZero hK).of_iso
    ((Mod.extendScalars (coefficientMap a Y)).leftDerivedFunctorIsoMapDerivedCategory.app K)

/-- The nearby cycles of a derived complete `𝒪_E`-complex are derived complete. -/
lemma derivedCompleteIntegers_chartNearbyCycles
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace (strictChart ι f)] [QuasiSeparatedSpace (strictChart ι f)]
    [CompactSpace (strictChartSpecial ι f)] [QuasiSeparatedSpace (strictChartSpecial ι f)]
    [CompactSpace (traitNearbyModel ι f).generic]
    [QuasiSeparatedSpace (traitNearbyModel ι f).generic]
    [CompactSpace (traitNearbyModel ι f).total] [QuasiSeparatedSpace (traitNearbyModel ι f).total]
    (B₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB₀ : derivedCompleteIntegers ℓ E.1 X B₀) :
    derivedCompleteIntegers ℓ E.1 (strictChartSpecial ι f)
      (chartNearbyCycles (Profinite.padicIntegersRingObj ℓ E.1) ι f B₀) :=
  derivedCompleteIntegers_leftDerivedUpperStar_obj (traitNearbyModel ι f).i
    (derivedCompleteIntegers_rightDerivedLowerStar_obj (traitNearbyModel ι f).j
      (derivedCompleteIntegers_leftDerivedUpperStar_obj (traitNearbyModel ι f).ε
        (derivedCompleteIntegers_leftDerivedUpperStar_obj (strictChartProjection ι f) hB₀)))

/-- The restriction to an open `V` of the nearby cycles of a bounded below, derived complete
`𝒪_E`-complex vanishes as soon as the restriction of the nearby cycles of its reduction does. -/
theorem isZero_restrict_chartNearbyCycles_of_residueField
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace (strictChart ι f)] [QuasiSeparatedSpace (strictChart ι f)]
    [CompactSpace (strictChartSpecial ι f)] [QuasiSeparatedSpace (strictChartSpecial ι f)]
    [CompactSpace (traitNearbyModel ι f).generic]
    [QuasiSeparatedSpace (traitNearbyModel ι f).generic]
    [CompactSpace (traitNearbyModel ι f).total] [QuasiSeparatedSpace (traitNearbyModel ι f).total]
    (V : (strictChartSpecial ι f).Opens) [CompactSpace V] [QuasiSeparatedSpace V]
    (B₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB₀ : derivedCompleteIntegers ℓ E.1 X B₀) (d : ℤ) [B₀.IsGE d]
    (h : IsZero (L((V.ι)^*⟦Profinite.continuousMapRingObj (integersResidueField ℓ E.1)⟧).obj
      (chartNearbyCycles _ ι f ((L(Mod.extendScalars (coefficientMap
        (Profinite.padicIntegersRingObjToResidueField ℓ E.1) X))).obj B₀)))) :
    IsZero ((L((V.ι)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj
      (chartNearbyCycles (Profinite.padicIntegersRingObj ℓ E.1) ι f B₀)) := by
  have hc := derivedCompleteIntegers_leftDerivedUpperStar_obj V.ι
    (derivedCompleteIntegers_chartNearbyCycles f ℓ E B₀ hB₀)
  have hR := (nearbyCyclesReduction.{u} ℓ E.1 k A ι X f).2 B₀ d inferInstance
  refine isZero_of_derivedCompleteIntegers_of_isZero_derivedReduction hc ?_
  refine (residueFieldModuleSheaf V ℓ E.1).mapDerivedCategory.map_isZero ?_
  exact h.of_iso (((derivedUpperStarExtendScalarsIso
    (Profinite.padicIntegersRingObjToResidueField ℓ E.1) V.ι).app _) ≪≫
      (L((V.ι)^*⟦_⟧)).mapIso (asIso (nearbyCyclesCoefficientMap
        (Profinite.padicIntegersRingObjToResidueField ℓ E.1) f B₀)))

/-- **Vanishing of `ℓ`-adic nearby cycles from the residue field.** Let `B₀` be a bounded below,
derived complete `𝒪_E`-complex on `X_proét` and `V` an open of the special fibre. If the nearby
cycles of the reduction `𝔽_E ⊗ᴸ B₀` vanish on `V`, so do the nearby cycles of
`ℚ̄_ℓ ⊗ᴸ_E (E ⊗ᴸ_{𝒪_E} B₀)`. -/
theorem isZero_restrict_chartNearbyCycles_padicAlgCl_of_residueField
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace (strictChart ι f)] [QuasiSeparatedSpace (strictChart ι f)]
    [CompactSpace (strictChartSpecial ι f)] [QuasiSeparatedSpace (strictChartSpecial ι f)]
    [CompactSpace (traitNearbyModel ι f).generic]
    [QuasiSeparatedSpace (traitNearbyModel ι f).generic]
    [CompactSpace (traitNearbyModel ι f).total] [QuasiSeparatedSpace (traitNearbyModel ι f).total]
    (V : (strictChartSpecial ι f).Opens) [CompactSpace V] [QuasiSeparatedSpace V]
    (B₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB₀ : derivedCompleteIntegers ℓ E.1 X B₀) (d : ℤ) [B₀.IsGE d]
    (h : IsZero (L((V.ι)^*⟦Profinite.continuousMapRingObj (integersResidueField ℓ E.1)⟧).obj
      (chartNearbyCycles _ ι f ((L(Mod.extendScalars (coefficientMap
        (Profinite.padicIntegersRingObjToResidueField ℓ E.1) X))).obj B₀)))) :
    IsZero (L((V.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (chartNearbyCycles _ ι f ((L(Mod.extendScalars (coefficientMap
        (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) X))).obj
          ((L(Mod.extendScalars (coefficientMap
            (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))).obj B₀)))) := by
  have hzero := isZero_restrict_chartNearbyCycles_of_residueField f ℓ E V B₀ hB₀ d h
  have hQ := nearbyCyclesRationalization.{u} ℓ E k A ι X f
  have hE := hQ.1 B₀ d inferInstance
  have : ((L(Mod.extendScalars (coefficientMap
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))).obj B₀).IsGE d :=
    isGE_leftDerivedFunctor_extendScalars_obj _ B₀ d
  have hP := hQ.2 ((L(Mod.extendScalars (coefficientMap
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))).obj B₀) d this
  have hz := isZero_leftDerivedFunctor_extendScalars_obj
    (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) (isZero_leftDerivedFunctor_extendScalars_obj
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) (Y := V) hzero)
  refine hz.of_iso ?_
  exact (L((V.ι)^*⟦_⟧)).mapIso ((asIso (nearbyCyclesCoefficientMap
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) f _)).symm ≪≫
      (L(Mod.extendScalars (coefficientMap
        (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) _))).mapIso
        (asIso (nearbyCyclesCoefficientMap
          (padicIntegersRingObjToContinuousMapRingObj ℓ E) f B₀)).symm) ≪≫
    ((derivedUpperStarExtendScalarsIso (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
      V.ι).app _).symm ≪≫
    (L(Mod.extendScalars (coefficientMap
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) V))).mapIso
      ((derivedUpperStarExtendScalarsIso (padicIntegersRingObjToContinuousMapRingObj ℓ E)
        V.ι).app _).symm

end Langlands.Henniart.Laumon
