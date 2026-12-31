import Langlands.Endoscopy.Classification.LocalAubertCoPrinciples
import Langlands.Endoscopy.Classification.PadicStagesProof
import Langlands.Endoscopy.Classification.PureRows
import Langlands.Endoscopy.SimultaneousTransfer.OrdinaryInductionTraceProof

/-! The bounded induction up to the co-tempered step of a given degree. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Tempered Tempered.InducedLabels CoTempered SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u v w i r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))
    (row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop)

/-- Full row families and earlier global comparisons strictly below the target.
At its degree use only the tempered rows, including the other groups. -/
structure BeforeCo : Prop where
  lower : ∀ N, N < G.degree →
    L.PadicRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀} F C row N
  prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G.degree
  top : L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F
    (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C) row G.degree

variable {F L C G row}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.BeforeCo.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀} F C G row)

/-- Through degree four the lower rows can all come from the pure ranges. -/
theorem BeforeCo.of_pure (hd : G.degree ≤ 4) (dual : G.degree = 4 → L.DualDimensions)
    (lower : ∀ N, N < G.degree →
      L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀} F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G.degree)
    (top : L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C) row G.degree) :
    L.BeforeCo.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀} F C G row :=
  ⟨fun N lt => (lower N lt).toRows (by omega) (fun _ => dual (by omega)),prior,top⟩

include inputs in
theorem BeforeCo.tempered (N : ℕ) (le : N ≤ G.degree) :
    L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C) row N := by
  rcases le.lt_or_eq with lt|rfl
  · exact ((inputs.lower N lt).degree N le_rfl).tempered
  · exact inputs.top

include rules inputs

/-- Apply bounded induction at the smaller index and finish its last two
comparisons using the strict inequality to the target. -/
theorem PadicCoPrinciples.belowCo :
    (L.row.componentClaims (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G := by
  intro H lt
  have earlier : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C H.degree := by
    intro J hj
    exact inputs.prior J (Nat.lt_trans hj lt)
  obtain ⟨prev,loc⟩ := rules.through padicStages ParabolicChart.ordinaryInductionTrace
    (inputs.lower H.degree lt) earlier (G := H) le_rfl
  obtain ⟨source,finish⟩ := inputs.prior H lt prev loc.restricted loc.allRows
  obtain ⟨_,unit,last⟩ := loc.finish source
  exact last (finish unit)

/-- The geometric and scalar data may use the two early hypotheses and
are needed at just the requested index in the top degree. -/
theorem PadicCoPrinciples.orbitalAtTop
    (aux : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
           let A := L.row.componentClaims D
           A.Below G → A.Hypothesis1104 G → A.Hypothesis511 G →
           ∃ (P : StarPlace.{u,u} (localWeilGroup F))
             (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree),
             L.PadicOrbitalRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F G P U) :
    let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
    let A := L.row.componentClaims D
    A.Below G ∧ C.restricted G ∧ A.LeviPackets G ∧
      ∃ (P : StarPlace.{u,u} (localWeilGroup F))
        (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree),
        L.PadicOrbitalStage.{u,v,w,i,r,o,a,l,b,m,d} F G P U D := by
  intro D A
  have below := rules.belowCo inputs
  have early := (rules.earlyRows (G := G) (L := L) (F := F) (C := D)
    inputs.tempered G le_rfl).early rules.steps
  obtain ⟨hp,levi,ht⟩ := L.row.componentBoundary D G below early
  obtain ⟨P,U,data⟩ := aux below hp ((L.row.componentHypothesis511_iff D G).mpr ht)
  exact ⟨below,early.restricted G rfl below,levi,P,U,
    data.stage rules.principal rules.steps.word inputs.tempered below⟩

end Langlands.Endoscopy.Classification.LocalSystem
