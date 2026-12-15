import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentCompactBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCompactBound

/-! # Central splitting from a compact multiplicity bound -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open private fixed_of_power from Langlands.Representation.RealReductive.Vogan.ZuckermanCentralSplit
open private realize_subquotient from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentCompactBound

variable {n : ℕ} {H Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
  {χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ}

theorem RealSegmentCentralProjection.of_split
    (hy : HasSpecifiedInfinitesimalCharacter (glReal n) Y.lieAction χ)
    (z : (glReal n).envelopingCenter) (hz : χ z = 1)
    (a : Y.Space →ₗ[ℂ] H.Space) (b : H.Space →ₗ[ℂ] Y.Space)
    (ha : Y.Intertwines H a) (hb : H.Intertwines Y b)
    (hba : b.comp a = LinearMap.id) (hab : a.comp b = lift ℂ H.lieAction z.val) :
    RealSegmentCentralProjection χ Y H := by
  refine ⟨z,a,b,hz,ha,hb,hba,hab,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl⟩ t
    have he := lift_apply_map_of_intertwines Y.lieAction H.lieAction a
      (fun A v => ha.2 A v) t.val y
    refine ⟨1,?_⟩
    rw [pow_one,LinearMap.sub_apply,← he,hy t,Module.algebraMap_end_apply,
      Module.algebraMap_end_apply,map_smul,sub_self]
  · intro hx
    obtain ⟨m,hm⟩ := hx z
    rw [hz,map_one] at hm
    have hid (y : H.Space) : lift ℂ H.lieAction z.val (lift ℂ H.lieAction z.val y) =
        lift ℂ H.lieAction z.val y := by
      rw [← hab,LinearMap.comp_apply,LinearMap.comp_apply]
      exact congrArg a (LinearMap.congr_fun hba (b y))
    exact ⟨b x,(LinearMap.congr_fun hab x).trans (fixed_of_power _ hid m x hm)⟩

/-- A quotient with scalar central action splits if a central element of
character value one kills its kernel. -/
theorem RealSegmentCentralProjection.of_quotient
    (hy : HasSpecifiedInfinitesimalCharacter (glReal n) Y.lieAction χ)
    (z : (glReal n).envelopingCenter) (hz : χ z = 1)
    (b : H.Space →ₗ[ℂ] Y.Space) (hb : H.Intertwines Y b) (hs : Function.Surjective b)
    (hk : LinearMap.ker b ≤ LinearMap.ker (lift ℂ H.lieAction z.val)) :
    RealSegmentCentralProjection χ Y H := by
  obtain ⟨s,h⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let a := (lift ℂ H.lieAction z.val).comp s
  have hab (x) : a (b x) = lift ℂ H.lieAction z.val x := by
    change lift ℂ H.lieAction z.val (s (b x)) = _
    rw [← sub_eq_zero,← map_sub]
    apply hk
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact LinearMap.congr_fun h _
  apply RealSegmentCentralProjection.of_split hy z hz a b _ hb _ (LinearMap.ext hab)
  · constructor
    · intro k y
      obtain ⟨x,rfl⟩ := hs y
      change a (Y.groupAction k (b x)) = H.groupAction k (a (b x))
      rw [← (show b (H.groupAction k x) = Y.groupAction k (b x) from hb.1 k x),hab,hab,realPair_center_compact]
    · intro X y
      obtain ⟨x,rfl⟩ := hs y
      change a (Y.lieAction X (b x)) = H.lieAction X (a (b x))
      rw [← (show b (H.lieAction X x) = Y.lieAction X (b x) from hb.2 X x),hab,hab,lift_center_commutes_lie]
  · ext y
    change b (lift ℂ H.lieAction z.val (s y)) = y
    rw [lift_apply_map_of_intertwines H.lieAction Y.lieAction b (fun X v => hb.2 X v),
      hy z,hz,map_one,Module.End.one_apply]
    exact LinearMap.congr_fun h _

/-- Saturation of the compact bound identifies the whole central summand. -/
def RealCompactCentralProjection : Prop :=
  ∀ (n : ℕ) (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (H Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair),
    RealSegmentCompactBound χ H Y → RealSegmentCharacterSubquotient χ H Y →
    IsAdmissibleGKModule Y.groupAction → RealSegmentCentralProjection χ Y H

theorem realCompactCentralProjection : RealCompactCentralProjection := by
  intro n χ H Y h hy hd
  obtain ⟨z,f,hχ,hf,hker⟩ := h
  obtain ⟨a,ha,b,hb,hb0,hbl⟩ := realize_subquotient z hχ f hf hker hy
    (fun T hT hTi => RealSwapSurjective.surjective_of_injective hd hd Y.isGKModule.1 Y.isGKModule.2.1
      T hT hTi LinearMap.id (fun _ _ => rfl) Function.injective_id)
  have hr (x : H.Space) (hx : lift ℂ H.lieAction z.val x = 0) : f x = 0 := by
    obtain ⟨y,hy⟩ := a.surjective (f x)
    have hh := hker (show b y - x ∈ LinearMap.ker f by rw [LinearMap.mem_ker,map_sub,hb,hy,sub_self])
    rw [LinearMap.mem_ker,map_sub,hx,sub_zero] at hh
    rw [← hy,hb0 _ hh,map_zero]
  let q := a.symm.toLinearMap.comp f
  have he (x) : a (q x) = f x := a.apply_symm_apply _
  refine RealSegmentCentralProjection.of_quotient hy.2.1 z hχ q ⟨?_,?_⟩ ?_ ?_
  · intro k x
    change q (H.groupAction k x) = Y.groupAction k (q x)
    apply a.injective
    rw [he,ha,he,hf]
  · intro X x
    change q (H.lieAction X x) = Y.lieAction X (q x)
    apply a.injective
    rw [he,← hbl,← sub_eq_zero,← map_sub,← map_sub]
    apply hr
    rw [lift_center_commutes_lie]
    have hh := hker (show x - b (q x) ∈ LinearMap.ker f by
      rw [LinearMap.mem_ker,map_sub,hb,he,sub_self])
    rw [LinearMap.mem_ker.mp hh,map_zero]
  · exact fun y => ⟨b y,a.injective ((he _).trans (hb y))⟩
  · intro x hx
    apply hker
    rw [LinearMap.mem_ker,← he,LinearMap.mem_ker.mp hx,map_zero]

#check RealCompactCentralProjection
end Langlands.NormalizedIntertwining.Archimedean
