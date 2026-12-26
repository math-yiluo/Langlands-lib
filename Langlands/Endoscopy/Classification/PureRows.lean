import Langlands.Endoscopy.Classification.SmallDegreeRows

/-! # Bounded local induction from the two pure ranges -/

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

/-- Tempered data and the auxiliary co-tempered calculations at each degree.
The latter may use the early packet hypotheses at the current degree. -/
structure PureRowsThrough (N : ℕ) : Prop where
  tempered : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
             ∀ n, n ≤ N → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F D row n
  aux : let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
        let A := L.row.componentClaims D
        ∀ H : Index (Quadratic (localWeilGroup F)), H.degree ≤ N → A.Below H →
          A.Hypothesis1104 H → A.Hypothesis511 H →
          L.PadicCoRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F H

variable {F L C G row} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)

include inputs

/-- Conversion to the input of the general induction in the small range. -/
theorem PureRowsThrough.toRows (hd : N ≤ 3) (dual : N = 3 → L.DualDimensions) :
    L.PadicRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀} F C row N :=
  ⟨fun n le => (inputs.tempered n le).degreeRows (le.trans hd) (fun _ => dual (by omega)),
    inputs.aux⟩

include rules

/-- Local relations use the mixed comparison only at the current index.
Positive forms for proper non-tempered rows enter only in the last implication. -/
theorem PadicCoPrinciples.beforeLate (le : G.degree ≤ N)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G)
    (mixed : L.row.MixedInput
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C) G) :
    (L.row.componentClaims C).AllParameters G ∧ (∀ ψ, L.PointRelations G ψ) ∧
    L.PointCoStage G ∧
    (∀ ψ, G.Tempered ψ → ((L.table G.extension).packet (G.key ψ)).MultiplicityFree ∧
      (L.table G.extension).UnitaryMembers (G.key ψ)) ∧
    (∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
      (L.table G.extension).EvenAction (G.key ψ) ∧
        (¬ (L.table G.extension).DistinctGood (G.key ψ) →
          (L.row.ops G.extension).NormalizedInduction (G.key ψ))) ∧
    ((∀ ψ, ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
        (L.table G.extension).UnitaryMembers (G.key ψ)) →
      L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G) := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have rows : ∀ n, n ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F D row n :=
    fun n hn => inputs.tempered n (hn.trans le)
  obtain ⟨er,step⟩ := (rules.binary F L.row D row).2 G.degree (rows _ le_rfl) G rfl
  obtain ⟨early,tests⟩ := step rules.steps
  have res := early.restricted G rfl below
  obtain ⟨hp,levi,ht⟩ := er.inputs rules.steps below
  have h511 := (L.row.componentHypothesis511_iff D G).mpr ht
  have data := inputs.aux G le below hp h511
  obtain ⟨pt,_,_,co,sep,rel,pc⟩ := rules.co rows below data
  obtain ⟨allR,action⟩ := (rules.steps.general.2 L.row D).2.1 G mixed hp.2 res hp.1 rel
  have ep : ∀ K, (L.table K).TrivialEndpoint := data.generators.endpoint
  have point := fun ψ => (L.relations_row ep G ψ).mp (allR ψ)
  have temp : A.TemperedStage G := early.tempered G rfl below res
  have unitT := fun ψ hψ => (tests below ψ hψ).2
  refine ⟨allR,point,pc,fun ψ hψ => ⟨(temp ψ hψ).2.1,unitT ψ hψ⟩,action,?_⟩
  intro proper
  have positive (ψ) (h : ¬ L.GlobalCase G ψ) : (L.table G.extension).UnitaryMembers (G.key ψ) := by
    by_cases htψ : G.Tempered ψ
    · exact unitT ψ htψ
    have pos : 0 < G.degree := by
      by_contra! hz
      exact htψ (Index.small_parameters (by omega : G.degree ≤ 1) ψ).1
    exact proper ψ htψ (fun good => h ⟨pos,htψ,good⟩)
  refine ⟨res,pt,?_,pc,sep,point,allR,positive,?_⟩
  · intro φ hφ
    have allEarly := rules.earlyRows (G := G) (L := L) (F := F) (C := D) rows
    have act := data.generators.actions rules.generators rules.steps allEarly below data.pairings
    have hz := (er.rows G rfl below res φ hφ).stage rules.steps below res hφ
    exact ⟨(ht G le_rfl φ hφ).2, data.pairings G le_rfl φ hφ, act G le_rfl φ hφ, hz.2.2.2⟩
  · intro _D _A source
    have used : A.unitarityInput G := by
      intro ψ hψ
      obtain ⟨X,disc,he⟩ := source ψ hψ
      exact ⟨X,disc,X.extract (allR ψ).1.2.2 he⟩
    have unit : A.UnitaryStage G := by
      intro ψ
      by_cases hg : L.GlobalCase G ψ
      · obtain ⟨X,disc,hx⟩ := used ψ hg
        exact X.unitary_members hg.1 hx disc
      exact positive ψ hg
    exact ⟨used, unit, fun spec => ⟨res,temp,hp,levi,h511,co,rel,allR,used,unit,spec⟩⟩

/-- Through degree three the proper and mixed inputs in the preceding result
are empty. Dimension compatibility enters only at the third degree. -/
theorem PadicCoPrinciples.pureStep (le : G.degree ≤ N) (hd : G.degree ≤ 3)
    (dual : G.degree = 3 → L.DualDimensions)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G) :
    L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
  apply (rules.beforeLate inputs le below (L.row.mixedInput_of_le_three _ hd)).2.2.2.2.2
  intro ψ ht hn
  exact (hn ((L.globalCase_iff_of_le_three hd (fun h => dual h G.extension) ψ).mpr ht).2.2).elim

include prior

/-- Only earlier indices need the full late comparison. -/
theorem PadicCoPrinciples.belowFour (hd : N ≤ 4) (dual : N = 4 → L.DualDimensions)
    (le : G.degree ≤ N) :
    (L.row.componentClaims (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have full : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N → A.Conclusion H := by
    intro H
    refine (standardDescent (Quadratic (localWeilGroup F))).1.induction
      (C := fun J => J.degree < N → A.Conclusion J) H ?_
    intro J ih lt
    have lower : A.Below J := fun K hk => ih K hk (Nat.lt_trans hk lt)
    have loc := rules.pureStep inputs lt.le (by omega) (fun _ => dual (by omega)) lower
    obtain ⟨source,finish⟩ := prior J lt lower loc.restricted loc.allRows
    obtain ⟨_,unit,doneJ⟩ := loc.finish source
    exact doneJ (finish unit)
  exact fun H lt => full H (Nat.lt_of_lt_of_le lt le)

/-- No compatibility of dual dimensions is needed for local packet relations
or multiplicity one at a bound of at most three. -/
theorem PadicCoPrinciples.smallPackets (hd : N ≤ 3) (le : G.degree ≤ N) :
    L.PointCoStage G ∧ ∀ ψ, L.PointRelations G ψ ∧ L.row.Relations G ψ ∧
      ((L.table G.extension).packet (G.key ψ)).MultiplicityFree ∧
      (G.Tempered ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) := by
  have below := rules.belowFour inputs prior (by omega) (fun h => by omega) le
  obtain ⟨allR,point,co,temp,_⟩ := rules.beforeLate inputs le below
    (L.row.mixedInput_of_le_three _ (le.trans hd))
  refine ⟨co,fun ψ => ⟨point ψ,allR ψ,?_,fun ht => (temp ψ ht).2⟩⟩
  rcases Index.pure_of_le_three (le.trans hd) ψ with ht | hc
  · exact (temp ψ ht).1
  · exact (co ψ hc).2.1

end Langlands.Endoscopy.Classification.LocalSystem
