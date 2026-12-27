import Langlands.Endoscopy.Classification.WordPacket

/-! # Degree induction with the pairing on each smaller packet -/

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

/-- A proper calculation only where neither the pure tempered result, the earlier
fibre nor the positive presentation in the mixed range gives unitarity. -/
def ParabolicAt (ψ : G.Param) : Prop :=
  ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    (G.CoTempered ψ ∨ ¬ ∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t) →
    L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
      ((L.row.ops G.extension).OriginInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ) ∨
        ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} ∧
        (L.row.ops G.extension).SpanningInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ))

/-- Mixed comparisons may use all the smaller packets. A calculation at the
Arthur element may also use all the current character relations. -/
structure WordDegree : Prop where
  mixed : L.PureRange C G → (∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G →
    ∀ φ, L.WordPacket H φ) → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.WordAt F G ψ
  proper : L.PureRange C G → (∀ ψ, L.WordPacket G ψ) → ∀ ψ, L.ParabolicAt.{u,v,w,i,r,o,a,l₀} F G ψ

variable {F L C G} {ψ : G.Param}
    {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)
    (previous : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N →
      L.WordDegree.{u,v,w,i,r,o,a,l₀} F C H)

theorem WordPacket.unitary (P : L.WordPacket G ψ)
    (below : (L.row.componentClaims C).Below G)
    (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (proper : L.ParabolicAt.{u,v,w,i,r,o,a,l₀} F G ψ) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  by_cases ht : G.Tempered ψ
  · exact P.tempered ht
  by_cases hd : (L.table G.extension).DistinctGood (G.key ψ)
  · have pos := Index.degree_pos_of_not_tempered ht
    obtain ⟨X,disc,he⟩ := src ⟨pos,ht,hd⟩
    exact X.unitary_members pos (X.extract P.relations.1.2.2 he) disc
  by_cases hu : G.CoTempered ψ ∨ ¬ ∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t
  · obtain ⟨strings,ind⟩ := proper ht hd hu
    rcases ind with origin | ⟨tr,span⟩
    · exact LocalSystem.unitary_of_origin.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations origin
    exact LocalSystem.unitary_of_spanning.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations tr span
  exact P.mixed ht (fun hc => hu (.inl hc)) (Classical.byContradiction fun hn => hu (.inr hn))

include rules inputs

theorem PadicCoPrinciples.wordStep (le : G.degree ≤ N)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G)
    (smaller : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ)
    (extra : L.WordDegree.{u,v,w,i,r,o,a,l₀} F C G) :
    (∀ ψ, L.WordPacket G ψ) ∧ L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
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
  have packets := fun φ => pureRows.word below smaller (extra.mixed pureRows smaller φ)
  have allR : A.AllParameters G := fun φ => (packets φ).relations
  have unit (φ) (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G φ) :=
    (packets φ).unitary (C := D) below src (extra.proper pureRows packets φ)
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

/-- The induction retains the smaller scalar and pairing conclusions as well
as the full degree stages, even on packets with repeated labels. -/
theorem PadicCoPrinciples.wordBelow (le : G.degree ≤ N) :
    (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G ∧
    ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  let S (J : Index (Quadratic (localWeilGroup F))) := A.Conclusion J ∧ ∀ φ, L.WordPacket J φ
  have full : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N → S H := by
    intro H
    refine (standardDescent (Quadratic (localWeilGroup F))).1.induction
      (C := fun J => J.degree < N → S J) H ?_
    intro J ih lt
    have lower : A.Below J := fun K hk => (ih K hk (Nat.lt_trans hk lt)).1
    obtain ⟨packets,loc⟩ := rules.wordStep inputs lt.le lower
      (fun K hk => (ih K hk (Nat.lt_trans hk lt)).2) (previous J lt)
    obtain ⟨source,finish⟩ := prior J lt lower loc.restricted loc.allRows
    obtain ⟨_,unit,doneJ⟩ := loc.finish source
    exact ⟨doneJ (finish unit),packets⟩
  exact ⟨fun H hH => (full H (Nat.lt_of_lt_of_le hH le)).1,
    fun H hH => (full H (Nat.lt_of_lt_of_le hH le)).2⟩

/-- At the bound, the packet calculation uses only the mixed comparison at
this key. The proper calculation enters the unitarity implication alone. -/
theorem PadicCoPrinciples.wordKey (le : G.degree ≤ N) (ψ : G.Param)
    (mixed : L.PureRange C G → (∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G →
      ∀ φ, L.WordPacket H φ) → ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.WordAt F G ψ) :
    L.WordPacket G ψ ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ →
        L.ParabolicAt.{u,v,w,i,r,o,a,l₀} F G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) := by
  obtain ⟨below,smaller⟩ := rules.wordBelow inputs prior previous le
  have pureRows := rules.pureRange inputs le below
  have packet := pureRows.word below smaller (mixed pureRows smaller)
  exact ⟨packet,packet.unitary below⟩

theorem PadicCoPrinciples.wordThrough (le : G.degree ≤ N)
    (extra : L.WordDegree.{u,v,w,i,r,o,a,l₀} F C G) :
    (∀ ψ, L.WordPacket G ψ) ∧ L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
  obtain ⟨below,smaller⟩ := rules.wordBelow inputs prior previous le
  exact rules.wordStep inputs le below smaller extra

end Langlands.Endoscopy.Classification.LocalSystem
