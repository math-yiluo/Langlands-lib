import Langlands.Endoscopy.Classification.MixedLate
import Langlands.Endoscopy.Classification.PadicLateProof
import Langlands.Endoscopy.Classification.GeneralStepProof

/-! # From the mixed rows to the late comparison and unitarity -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Index
universe u v w i h o a e j z b l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}

private theorem smaller_packets (below : (L.componentClaims C).Below G) :
    (L.claims C).SmallerPackets G := by
  intro H hH
  obtain ⟨-, -, -, -, -, -, -, hh, -⟩ := below H hH
  exact hh

theorem positive_of_properRow (below : (L.componentClaims C).Below G)
    (allG : (L.componentClaims C).AllParameters G) (ψ : G.Param) (ht : ¬ G.Tempered ψ)
    (hd : ¬ (L.table G.extension).DistinctGood (G.key ψ)) (hs : L.TowerStrings F G.extension)
    (hr : L.ProperRow.{u,v,w,i,h,o,a,l} F G ψ) :
    (L.table G.extension).PositiveInduction (L.ops G.extension).linear (G.key ψ) ∧
      (L.table G.extension).UnitaryMembers (G.key ψ) := by
  have smaller := L.smaller_packets F below
  have hn : (L.ops G.extension).NormalizedInduction (G.key ψ) := by
    rcases hr with hm | hr
    · exact (hm.relations (C := C) smaller ht).2.2 hd
    · exact normalizedInductionOfSmaller L C G smaller allG ψ ht hd hr
  obtain ⟨E,hE⟩ := L.of_towerStrings F hs
  have hp := (lateSpeh (L.ops G.extension).linear E).2 (G.key ψ) (hE _) hn
  exact ⟨hp, L.component_unitary_of_induction below ψ hp⟩

variable {N : ℕ}
    (s : L.MixedLateSources.{u,v,w,i,h,o,a,e,j,z,b,l} F
      (L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C) N)

include s in
theorem mixedLateSteps (hG : G.degree = N) :
    L.ComponentLateSteps (L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C) G := by
  let D := L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C
  constructor
  · intro below allG
    exact L.lateInput_of_earlier (C := D) allG (s.earlier G hG below allG)
  intro below allG late ψ
  by_cases ht : G.Tempered ψ
  · exact (L.of_padicTests F ht (allG ψ).1.2.1 (s.tempered G hG below ψ ht)).2
  by_cases hd : (L.table G.extension).DistinctGood (G.key ψ)
  · have hpos := degree_pos_of_not_tempered ht
    obtain ⟨T,hT,he⟩ := late ψ ⟨hpos,ht,hd⟩
    exact T.unitary_members hpos he hT
  have hr : L.ProperRow.{u,v,w,i,h,o,a,l} F G ψ := by
    by_cases hc : G.CoTempered ψ
    · exact s.coProper G hG below allG ψ ht hc hd
    · exact .inl (s.mixed G hG (L.smaller_packets F below) (s.restricted G hG below)
        (fun φ _ => allG φ) (fun φ _ => allG φ) ψ ht hc)
  exact (L.positive_of_properRow F below allG ψ ht hd (s.strings G hG below allG ψ ht hd) hr).2

end LocalSystem

theorem mixedLate : MixedLateStatement.{u,v,w,i,h,o,a,e,j,z,b,l} := by
  intro p _ F W L C D A S
  refine ⟨fun G below allG => L.positive_of_properRow F (C := D) below allG,
    fun N s G hG => L.mixedLateSteps F (C := C) s hG, ?_⟩
  have assemble (N : ℕ) (s : S N) (G : Index (Quadratic W)) (hG : G.degree = N)
      (below : A.Below G) (ht : ∀ ψ, G.Tempered ψ → L.Relations G ψ) (hc : A.CoRelations G) :
      A.AllParameters G ∧ A.unitarityInput G ∧ A.UnitaryStage G := by
    have allG : A.AllParameters G := (s.mixed G hG).allParameters
      (L.smaller_packets F below) (s.restricted G hG below) ht hc
    have steps := L.mixedLateSteps F (C := C) s hG
    have late := steps.1 below allG
    exact ⟨allG,late,steps.2 below allG late⟩
  refine ⟨fun s G => assemble _ (s _) G rfl, ?_⟩
  intro s below ht hc
  obtain ⟨allG,-,hu⟩ := assemble 4 s (oddSO 2) rfl below ht hc
  exact ⟨allG (mixedPlane W),hu (mixedPlane W)⟩

end Langlands.Endoscopy.Classification
