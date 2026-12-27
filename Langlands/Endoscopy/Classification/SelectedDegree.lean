import Langlands.Endoscopy.Classification.SelectedPackets

/-! # Degree induction with a selected proper presentation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Index Tempered Tempered.InducedLabels SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u v w i r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))

/-- Linear factor strings for proper keys. At a co-tempered key use
an origin calculation or the spanning calculation with the trace formula. -/
def ProperAt (ψ : G.Param) : Prop :=
  ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
    (G.CoTempered ψ →
      (L.row.ops G.extension).OriginInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ) ∨
        ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} ∧
        (L.row.ops G.extension).SpanningInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ))

/-- The mixed comparison may depend on the pure ranges. The proper
positivity calculation may also use all the local packets. -/
structure SelectedDegree : Prop where
  mixed : L.PureRange C G → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.MixedAt G ψ
  proper : L.PureRange C G → (∀ ψ, L.SelectedPacket G ψ) → ∀ ψ, L.ProperAt.{u,v,w,i,r,o,a,l₀} F G ψ

variable {F L C G} {ψ : G.Param}
    {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)
    (previous : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N →
      L.SelectedDegree.{u,v,w,i,r,o,a,l₀} F C H)

theorem SelectedPacket.unitary_of_proper (P : L.SelectedPacket G ψ)
    (below : (L.row.componentClaims C).Below G)
    (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (proper : L.ProperAt.{u,v,w,i,r,o,a,l₀} F G ψ) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  by_cases hc : G.CoTempered ψ
  · apply P.positive src
    intro ht hd
    obtain ⟨strings,ind⟩ := proper ht hd
    rcases ind hc with origin | ⟨tr,span⟩
    · exact LocalSystem.unitary_of_origin.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations origin
    exact LocalSystem.unitary_of_spanning.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations tr span
  exact P.unitary.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀,l₀} below src
    (fun ht _ hd => (proper ht hd).1) (fun h => (hc h).elim)

include rules inputs

/-- The entire local step, without a degree bound or a global comparison
at the current degree. -/
theorem PadicCoPrinciples.selectedStep (le : G.degree ≤ N)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G)
    (extra : L.SelectedDegree.{u,v,w,i,r,o,a,l₀} F C G) :
    (∀ ψ, L.SelectedPacket G ψ) ∧ L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have rows : ∀ n, n ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F D row n :=
    fun n hn => inputs.tempered n (hn.trans le)
  obtain ⟨er,step⟩ := (rules.binary F L.row D row).2 G.degree (rows _ le_rfl) G rfl
  obtain ⟨early,tests⟩ := step rules.steps
  have res := early.restricted G rfl below
  have temp := early.tempered G rfl below res
  obtain ⟨hp,levi,ht⟩ := er.inputs rules.steps below
  have h511 := (L.row.componentHypothesis511_iff D G).mpr ht
  have data := inputs.aux G le below hp h511
  obtain ⟨pt,_,_,co,sep,rel,pc⟩ := rules.co rows below data
  have pureRows : L.PureRange C G := ⟨data.generators.endpoint,res,hp,
    fun φ hφ => ⟨(temp φ hφ).2.1,(tests below φ hφ).2⟩,pc⟩
  have packets := fun φ => pureRows.selected (extra.mixed pureRows φ)
  have allR : A.AllParameters G := fun φ => (packets φ).relations
  have unit (φ) (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G φ) :=
    (packets φ).unitary_of_proper (C := D) below src (extra.proper pureRows packets φ)
  refine ⟨packets,res,pt,?_,pc,sep,fun φ => (packets φ).point,allR,
    fun φ hn => unit φ (fun hg => (hn hg).elim),?_⟩
  · intro φ hφ
    have allEarly := rules.earlyRows (G := G) (L := L) (F := F) (C := D) rows
    have act := data.generators.actions rules.generators rules.steps allEarly below data.pairings
    have hz := (er.rows G rfl below res φ hφ).stage rules.steps below res hφ
    exact ⟨(ht G le_rfl φ hφ).2,data.pairings G le_rfl φ hφ,act G le_rfl φ hφ,hz.2.2.2⟩
  · intro _D _A source
    have used : A.unitarityInput G := by
      intro φ hφ
      obtain ⟨X,disc,he⟩ := source φ hφ
      exact ⟨X,disc,X.extract (allR φ).1.2.2 he⟩
    have hu : A.UnitaryStage G := fun φ => unit φ (source φ)
    exact ⟨used,hu,fun spec => ⟨res,temp,hp,levi,h511,co,rel,allR,used,hu,spec⟩⟩

include prior previous

/-- Full conclusions strictly below the bound use the earlier fibre
before the last spectral comparison in each degree. -/
theorem PadicCoPrinciples.selectedBelow (le : G.degree ≤ N) :
    (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have full : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N → A.Conclusion H := by
    intro H
    refine (standardDescent (Quadratic (localWeilGroup F))).1.induction
      (C := fun J => J.degree < N → A.Conclusion J) H ?_
    intro J ih lt
    have lower : A.Below J := fun K hk => ih K hk (Nat.lt_trans hk lt)
    have loc := (rules.selectedStep inputs lt.le lower (previous J lt)).2
    obtain ⟨source,finish⟩ := prior J lt lower loc.restricted loc.allRows
    obtain ⟨_,unit,doneJ⟩ := loc.finish source
    exact doneJ (finish unit)
  exact fun H lt => full H (Nat.lt_of_lt_of_le lt le)

/-- At the bound, only one mixed comparison and one positivity
calculation are needed to evaluate a particular packet. -/
theorem PadicCoPrinciples.selectedKey (le : G.degree ≤ N) (ψ : G.Param)
    (mixed : L.PureRange C G → ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.MixedAt G ψ) :
    L.SelectedPacket G ψ ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ →
        L.ProperAt.{u,v,w,i,r,o,a,l₀} F G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) := by
  have below := rules.selectedBelow inputs prior previous le
  have pureRows := rules.pureRange inputs le below
  have packet := pureRows.selected (mixed pureRows)
  exact ⟨packet,packet.unitary_of_proper below⟩

theorem PadicCoPrinciples.selectedThrough (le : G.degree ≤ N)
    (extra : L.SelectedDegree.{u,v,w,i,r,o,a,l₀} F C G) :
    (∀ ψ, L.SelectedPacket G ψ) ∧ L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G :=
  rules.selectedStep inputs le (rules.selectedBelow inputs prior previous le) extra

end Langlands.Endoscopy.Classification.LocalSystem
