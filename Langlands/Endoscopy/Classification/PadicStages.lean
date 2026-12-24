import Langlands.Endoscopy.Classification.BinaryRows
import Langlands.Endoscopy.Classification.ChartInduction
import Langlands.Endoscopy.Classification.MixedLate

/-! # Local relations and the two late steps at fixed standard degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Index Tempered Tempered.InducedLabels SimultaneousTransfer
universe u v w i h o a e j z b l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop)

/-- The rows used before the global extraction. On proper mixed parameters
reuse the induction in the mixed row. Only proper co-tempered parameters
outside the tempered range need separate parabolic charts. -/
structure DegreeRows (N : ℕ) : Prop where
  tempered : L.PadicRows F C row N
  mixed : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N → L.MixedInput C G
  proper : ∀ G : Index (Quadratic (localWeilGroup F)), G.degree = N →
    (L.componentClaims C).Below G → (L.componentClaims C).AllParameters G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (G.CoTempered ψ → L.InductionCatalog F G.extension ∧
        (L.ops G.extension).OnePairCharts.{u,v,w,i,h,o,a,l} (G.key ψ)) ∧
      (¬ G.CoTempered ψ → L.TowerStrings F G.extension)

end LocalSystem

/-- The local part includes unitarity off the global range. The earlier
global comparison is supplied separately to the two late steps. -/
def PadicStagesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} W) (C : Comparisons W)
      (row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop),
      let D := L.lateComparisons.{u,v,w,i,u,max u h,o,a,e,j,z,b} C
      let A := L.componentClaims D
      let S := L.DegreeRows.{u,v,w,i,h,o,a,l} F D row
      let E := L.EarlierInput.{u,v,w,i,u,max u h,o,a,e,j,z,b}
      RowPrinciples row → ParabolicChart.OrdinaryInductionTraceStatement.{u,max u h} →
      (∀ N, S N → ∀ G : Index (Quadratic W), G.degree = N →
        L.ComponentEarly D G ∧
        (A.Below G → L.PacketInput G ∧ A.LeviPackets G ∧ L.ComponentTemperedInput G) ∧
        (A.Below G → A.CoRelations G → A.AllParameters G ∧
          ∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
        ((A.Below G → A.AllParameters G → E G) → L.ComponentLateSteps D G) ∧
        (A.Below G → A.CoRelations G → (A.AllParameters G → E G) →
          A.AllParameters G ∧ A.unitarityInput G ∧ A.UnitaryStage G)) ∧
      (¬ (oddSO 2).Tempered (mixedPlane W) ∧ ¬ (oddSO 2).CoTempered (mixedPlane W) ∧
        (S 4 → A.Below (oddSO 2) → A.CoRelations (oddSO 2) →
          (A.AllParameters (oddSO 2) → E (oddSO 2)) → L.Relations (oddSO 2) (mixedPlane W) ∧
            (L.table none).UnitaryMembers ((oddSO 2).key (mixedPlane W))))

end Langlands.Endoscopy.Classification
