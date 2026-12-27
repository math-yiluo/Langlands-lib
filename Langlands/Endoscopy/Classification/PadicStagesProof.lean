import Langlands.Endoscopy.Classification.PadicStages
import Langlands.Endoscopy.Classification.BinaryRowsProof
import Langlands.Endoscopy.Classification.ChartInductionProof
import Langlands.Endoscopy.Classification.MixedLateProof

/-! # Separation of the proper and discrete cases at fixed standard degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Index Tempered Tempered.InducedLabels SimultaneousTransfer
universe u v w i h o a e j z b l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    {C : Comparisons (localWeilGroup F)} {row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop}
    {N : ℕ} (s : L.DegreeRows.{u,v,w,i,h,o,a,l} F C row N)
    (rules : RowPrinciples row) (ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u h})
    {G : Index (Quadratic (localWeilGroup F))}

include s rules ord in
theorem unitary_off_global (hG : G.degree = N) (below : (L.componentClaims C).Below G)
    (allG : (L.componentClaims C).AllParameters G) (ψ : G.Param) (outside : ¬ L.GlobalCase G ψ) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  obtain ⟨early,tests⟩ := ((binaryRows F L C row).2 N s.tempered G hG).2 rules
  by_cases ht : G.Tempered ψ
  · exact (tests below ψ ht).2
  have hd : ¬ (L.table G.extension).DistinctGood (G.key ψ) :=
    fun h => outside ⟨degree_pos_of_not_tempered ht,ht,h⟩
  have proper := s.proper G hG below allG ψ ht hd
  by_cases hc : G.CoTempered ψ
  · obtain ⟨cat,charts⟩ := proper.1 hc
    have rowData := (chartInduction F L C G cat).2.2.2 ord below ψ charts
    exact (rowData.2.2.2 allG ht hd).2
  have packet := (L.componentBoundary C G below early).1
  have mixed := s.mixed G hG packet.2 (s.tempered.restricted G hG below) packet.1
    (fun φ _ => allG φ) ψ ht hc
  exact (L.positive_of_properRow.{u,v,w,i,h,o,a,l} F below allG ψ ht hd (proper.2 hc)
    (.inl mixed)).2

end LocalSystem

theorem padicStages : PadicStagesStatement.{u,v,w,i,h,o,a,e,j,z,b,l} := by
  intro p _ F W L C row D A S E rules ord
  have assemble (N : ℕ) (s : S N) (G : Index (Quadratic W)) (hG : G.degree = N) :
      L.ComponentEarly D G ∧
      (A.Below G → L.PacketInput G ∧ A.LeviPackets G ∧ L.ComponentTemperedInput G) ∧
      (A.Below G → A.CoRelations G → A.AllParameters G ∧
        ∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
      ((A.Below G → A.AllParameters G → E G) → L.ComponentLateSteps D G) ∧
      (A.Below G → A.CoRelations G → (A.AllParameters G → E G) →
        A.AllParameters G ∧ A.unitarityInput G ∧ A.UnitaryStage G) := by
    have early := (((binaryRows F L D row).2 N s.tempered G hG).2 rules).1
    have boundary := fun below => L.componentBoundary D G below early
    have all (below : A.Below G) (hc : A.CoRelations G) : A.AllParameters G := by
      obtain ⟨ht,smaller⟩ := (boundary below).1
      exact (s.mixed G hG).allParameters smaller (s.tempered.restricted G hG below) ht hc
    have localPart := L.unitary_off_global F s rules ord hG
    have steps (earlier : A.Below G → A.AllParameters G → E G) : L.ComponentLateSteps D G := by
      refine ⟨fun below allG => L.lateInput_of_earlier (C := D) allG (earlier below allG), ?_⟩
      intro below allG late ψ
      by_cases hg : L.GlobalCase G ψ
      · obtain ⟨T,hT,he⟩ := late ψ hg
        exact T.unitary_members hg.1 he hT
      exact localPart below allG ψ hg
    refine ⟨early,boundary,fun below hc => ⟨all below hc,localPart below (all below hc)⟩,steps,?_⟩
    intro below hc earlier
    have allG := all below hc
    have both := steps (fun _ => earlier)
    have late := both.1 below allG
    exact ⟨allG,late,both.2 below allG late⟩
  refine ⟨assemble,mixedPlane_not_tempered W,mixedPlane_not_coTempered W,?_⟩
  intro s below hc earlier
  obtain ⟨allG,-,hu⟩ := (assemble 4 s (oddSO 2) rfl).2.2.2.2 below hc earlier
  exact ⟨allG (mixedPlane W),hu (mixedPlane W)⟩

end Langlands.Endoscopy.Classification
