import Langlands.Endoscopy.Classification.PadicCoRows
import Langlands.Endoscopy.Classification.PadicStages

/-! # Bounded induction for the p-adic local relations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Tempered Tempered.InducedLabels SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u v w i r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))
    (row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop)

/-- Local conclusions before the earlier global fibre is used at this index.
The last field records the two subsequent implications in their order. -/
structure PadicAt : Prop where
  restricted : C.restricted G
  packet : L.PointPacketInput G
  tempered : ∀ φ, G.Tempered φ →
    let B := L.table G.extension
    let x := G.key φ
    B.ComponentTemperedSubset x ∧ B.PairingBijection x ∧ B.EvenAction x ∧
      ∀ p : B.Presentation x, 0 < p.t → B.TemperedMembers x
  co : L.PointCoStage G
  separated : (L.row.componentClaims C).BridgeInputs G
  relations : ∀ ψ, L.PointRelations G ψ
  allRows : (L.row.componentClaims C).AllParameters G
  positive : ∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)
  finish : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
           let A := L.row.componentClaims D
           L.row.EarlierInput.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G →
             A.unitarityInput G ∧ A.UnitaryStage G ∧ (C.spectral G → A.Conclusion G)

/-- The current local data can use only full conclusions in smaller degree
and the two early hypotheses. The latter are explicit in the co-tempered input. -/
structure PadicRowsThrough (N : ℕ) : Prop where
  degree : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
           ∀ n, n ≤ N → L.row.DegreeRows.{u,v,w,i,max (u+1) r,o,a,l₀} F D row n
  aux : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
        let A := L.row.componentClaims D
        ∀ H : Index (Quadratic (localWeilGroup F)), H.degree ≤ N → A.Below H →
          A.Hypothesis1104 H → A.Hypothesis511 H →
          L.PadicCoRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F H

/-- Earlier global extraction and final spectral comparison strictly below a bound. -/
def PadicPrior (N : ℕ) : Prop :=
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N → A.Below H → C.restricted H →
    A.AllParameters H → L.row.EarlierInput.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} H ∧
      (A.UnitaryStage H → C.spectral H)

variable {F L C G row} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (stages : PadicStagesStatement.{u,v,w,i,max (u+1) r,o,a,e₀,j₀,z₀,b₀,l₀})
    (trace : ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r})
    (inputs : L.PadicRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)

include rules stages trace inputs

/-- All local relations at one degree, with only the late steps left over. -/
theorem PadicCoPrinciples.localStep (le : G.degree ≤ N)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G) :
    L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have step := (stages F L.row C row rules.steps trace).1 G.degree (inputs.degree G.degree le) G rfl
  obtain ⟨early,boundary,mixed,late,_⟩ := step
  obtain ⟨hp,levi,ht⟩ := boundary below
  have h511 := (L.row.componentHypothesis511_iff D G).mpr ht
  have data := inputs.aux G le below hp h511
  have tempRows : ∀ n, n ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F D row n :=
    fun n hn => (inputs.degree n (hn.trans le)).tempered
  obtain ⟨pt,_,_,co,sep,rel,pc⟩ := rules.co tempRows below data
  obtain ⟨allR,positive⟩ := mixed below rel
  have ep : ∀ K, (L.table K).TrivialEndpoint := data.generators.endpoint
  have res := early.restricted G rfl below
  refine ⟨res, pt, ?_, pc, sep, fun ψ => (L.relations_row ep G ψ).mp (allR ψ), allR, positive, ?_⟩
  · intro φ hφ
    have er := rules.earlyRows (G := G) (L := L) (F := F) (C := D) tempRows
    have act := data.generators.actions rules.generators rules.steps er below data.pairings
    have hz := ((er G le_rfl).rows G rfl below res φ hφ).stage rules.steps below res hφ
    exact ⟨(ht G le_rfl φ hφ).2, data.pairings G le_rfl φ hφ, act G le_rfl φ hφ, hz.2.2.2⟩
  · intro _D _A source
    obtain ⟨extract,forms⟩ := late (fun _ _ => source)
    have used : A.unitarityInput G := extract below allR
    have unit := forms below allR used
    exact ⟨used, unit, fun spec => ⟨res, early.tempered G rfl below res, hp, levi, h511,
      co, rel, allR, used, unit, spec⟩⟩

include prior in
/-- Global inputs are required only below the bound. In particular all
families at the top degree have local relations before any of their final
comparisons are invoked. -/
theorem PadicCoPrinciples.through (le : G.degree ≤ N) :
    let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
    (L.row.componentClaims D).Below G ∧ L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have full : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N → A.Conclusion H := by
    intro H
    refine (standardDescent (Quadratic (localWeilGroup F))).1.induction
      (C := fun J => J.degree < N → A.Conclusion J) H ?_
    intro J ih lt
    have lower : A.Below J := fun K hk => ih K hk (Nat.lt_trans hk lt)
    have loc := rules.localStep stages trace inputs lt.le lower
    obtain ⟨source,finish⟩ := prior J lt lower loc.restricted loc.allRows
    obtain ⟨_,unit,doneJ⟩ := loc.finish source
    exact doneJ (finish unit)
  have below : A.Below G := fun H lt => full H (Nat.lt_of_lt_of_le lt le)
  exact ⟨below, rules.localStep stages trace inputs le below⟩

end Langlands.Endoscopy.Classification.LocalSystem
