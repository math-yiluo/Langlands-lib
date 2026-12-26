import Langlands.Endoscopy.Classification.PadicLate
import Langlands.Endoscopy.Classification.ComponentLateProof
import Langlands.Endoscopy.Classification.BinaryTransferProof
import Langlands.Endoscopy.Classification.BlockStringsProof

/-! # Proof of the two late steps on a local Weil group -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Langlands.Weil.Local

universe u v w i h o a e j z b l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    {G : Index (Quadratic (localWeilGroup F))}

theorem of_padicTests {ψ : G.Param} (ht : G.Tempered ψ)
    (he : (L.transfer G.extension).ECR1 (G.key ψ)) (ts : L.PadicTests F G ψ) :
    (L.table G.extension).ComponentTemperedMembers (G.key ψ) ∧
      (L.table G.extension).UnitaryMembers (G.key ψ) := by
  apply L.of_temperedTests
  refine ⟨?_, ts.1⟩
  intro ha
  rcases ts.2 ha with hc | ⟨rfl, e, h⟩
  · intro k
    exact binaryCharacters.{u,v,w,i,u,max u h,o,a}.2.1 _ ha hc _
  · exact (binaryTransfer F L e ψ ht ha he h).2.1 ha

theorem of_towerStrings {K : Option (Quadratic (localWeilGroup F))}
    (hs : L.TowerStrings F K) : ∃ E : PadicField.{u} p, ∀ x,
      (L.ops K).linear.ProperSpeh.{u,v,w,i,u,max u h,o,u,h} E x := by
  obtain ⟨E,ρ,M,e,c,hc,ht⟩ := hs
  exact ⟨E, (blockStrings.{u,v,w,i,u,h,o} E e c hc (L.table K) M.weilRow).2 _ ht⟩

variable (C : Comparisons (localWeilGroup F))

theorem padicLateSteps (N : ℕ)
    (s : L.PadicLateSources.{u,v,w,i,h,o,a,e,j,z,b,l} F
      (L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C) N)
    (hG : G.degree = N) :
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
  have smaller : (L.claims D).SmallerPackets G := by
    intro H hH
    obtain ⟨-, -, -, -, -, -, -, hh, -⟩ := below H hH
    exact hh
  obtain ⟨hr,hs⟩ := s.proper G hG below allG ψ ht hd
  obtain ⟨E,hE⟩ := L.of_towerStrings F hs
  have hn := normalizedInductionOfSmaller L D G smaller allG ψ ht hd hr
  exact L.component_unitary_of_induction below ψ
    ((lateSpeh (L.ops G.extension).linear E).2 (G.key ψ) (hE _) hn)

end LocalSystem

theorem padicLate : PadicLateStatement.{u,v,w,i,h,o,a,e,j,z,b,l} := by
  intro p _ F W L C D A S
  refine ⟨fun G ψ ht he => L.of_padicTests F ht he, ?_, ?_⟩
  · intro N s G hG
    refine ⟨?_, L.padicLateSteps F C N s hG⟩
    intro below early ψ ht
    obtain ⟨hr,hm⟩ := early ψ ht
    exact ⟨hr, hm, (L.of_padicTests F ht hr.1.2.1 (s.tempered G hG below ψ ht)).1⟩
  intro s
  have both : ∀ G, A.Below G → A.AllParameters G → A.unitarityInput G ∧ A.UnitaryStage G := by
    intro G below allG
    have steps := L.padicLateSteps F C G.degree (s _) (G := G) rfl
    have late := steps.1 below allG
    exact ⟨late, steps.2 below allG late⟩
  exact ⟨both, mixedPlane_not_tempered W, mixedPlane_not_coTempered W,
    fun below allG => (both (oddSO 2) below allG).2 (mixedPlane W)⟩

end Langlands.Endoscopy.Classification
