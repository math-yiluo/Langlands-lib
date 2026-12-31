import Langlands.Stabilization.Global.HeckeSelectedFactors

/-! # Selection and the one-place embedding -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y t

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
  {E : PositiveExpansion.{w,i,0,k,z} A} (K : Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)

private def coordinates (C : ∀ e, K.CompactCoordinates e) (h : K.SingleFactors C)
    (e : K.U) : (K.selected C h).CompactCoordinates e :=
  ⟨(C e).ordinary, (C e).point, (C e).scale, (C e).pull, (C e).arch, (C e).level,
    (C e).finite, (C e).outside⟩

private theorem insert_single (C : ∀ e, K.CompactCoordinates e) (l : K.active) (v : K.S)
    (g : (K.system v).H ((K.P v).coord (K.label l v))) :
    K.insertLabel C l (Pi.mulSingle v g) = ofPlace F _ v.val
      (((C (K.activeDatum l)).point v).symm (cast (congrArg (K.system v).H (K.coordinate l v)) g)) := by
  apply ext_atPlace F _
  intro i
  unfold insertLabel
  by_cases hi : i = v.val
  · subst i
    rw [atPlace_finiteSetInsertion_of_mem _ _ _ _ v.property, atPlace_ofPlace_same]
    simp only [Pi.mulSingle_eq_same]
  rw [atPlace_ofPlace_of_ne _ _ _ _ hi]
  by_cases h : i ∈ K.S
  · have hn : (⟨i,h⟩ : K.S) ≠ v := fun he => hi (congrArg Subtype.val he)
    rw [atPlace_finiteSetInsertion_of_mem _ _ _ _ h, Pi.mulSingle_eq_of_ne hn]
    have hone {a b : (K.system (⟨i,h⟩ : K.S)).E} (he : a = b) :
        cast (congrArg (K.system ⟨i,h⟩).H he) (1 : (K.system ⟨i,h⟩).H a) = 1 := by
      subst b
      rfl
    rw [hone (K.coordinate l ⟨i,h⟩), map_one]
  exact atPlace_finiteSetInsertion_of_not_mem _ _ _ _ h

private theorem occurrences (C : ∀ e, K.CompactCoordinates e) (h : K.SingleFactors C) :
    (K.selected C h).LocalOccurrences (coordinates K C h) := by
  refine ⟨fun l => l.property.choose_spec, fun l v => (h l v).choose_spec.choose_spec.1, ?_⟩
  intro l v
  obtain ⟨T,hT,ht⟩ := (h l v).choose_spec.choose_spec.2
  refine ⟨T, hT, ?_⟩
  intro g x
  exact (ht g x).trans (congrArg (fun u => (E.rep l.val).π u (T x))
    (insert_single (K.selected C h) (coordinates K C h) l v g).symm)

end FamilySystem.PositiveExpansion.Localization

open FamilySystem.PositiveExpansion.Localization in
theorem heckeSelectedFactors : HeckeSelectedFactorsStatement.{w,i,k,z,d,a₁,b₁,c₁,y,t} := by
  intro L F _ _ G _ W _ _ M a D A E K C h central hc hr hs
  have hc' : (K.selected C h).CoordinateData (coordinates K C h) :=
    ⟨hc.finiteType, hc.forward, hc.backward, hc.calibrated⟩
  have hr' : (K.selected C h).RowData.{w,i,k,z,d,a₁,b₁,c₁,y,t} central :=
    ⟨hr.blocks, hr.twist, hr.transfer, hr.stable, hr.separate, hr.standards, hr.charts⟩
  obtain ⟨R,_⟩ := (L.localFactors L.individual L.discrete L.haar L.spherical L.pure L.copy
    _ _ hs hc' (occurrences K C h)).2 central hr'
  exact ⟨R⟩

end Langlands.Stabilization.Global
