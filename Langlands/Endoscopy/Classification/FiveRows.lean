import Langlands.Endoscopy.Classification.FirstMixedPackets
import Langlands.Endoscopy.Classification.OriginInduction

/-! # Packet induction through standard degree five -/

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

/-- The only proper calculation used in the first two mixed degrees. -/
def OriginAt (ψ : G.Param) : Prop :=
  G.CoTempered ψ → ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
      (L.row.ops G.extension).OriginInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ)

/-- Isolation may use the two pure ranges. The proper calculation may
also use the local relations, before invoking any global fibre at this degree. -/
structure IsolatedDegree : Prop where
  mixed : L.PureRange C G → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.IsolationAt G ψ
  proper : L.PureRange C G → (∀ ψ, L.FirstPacket G ψ) → ∀ ψ, L.OriginAt.{u,v,w,i,r,o,a,l₀} F G ψ

variable {F L C G} {ψ : G.Param}
    {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)

theorem FirstPacket.unitary_of_origin (P : L.FirstPacket G ψ)
    (below : (L.row.componentClaims C).Below G)
    (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (proper : L.OriginAt.{u,v,w,i,r,o,a,l₀} F G ψ) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  apply P.unitary src
  intro hc ht hd
  obtain ⟨strings,origin⟩ := proper hc ht hd
  exact LocalSystem.unitary_of_origin.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations origin

include rules inputs

/-- Complete the local stage from isolation and the single proper calculation.
The earlier global input and spectral comparison are used in that order. -/
theorem PadicCoPrinciples.isolationStep (le : G.degree ≤ N) (hd : G.degree ≤ 5)
    (below : (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G)
    (extra : L.IsolatedDegree.{u,v,w,i,r,o,a,l₀} F C G) :
    (∀ ψ, L.FirstPacket G ψ) ∧ L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G := by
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
  have packets := fun φ => pureRows.atKey hd (extra.mixed pureRows φ)
  have allR : A.AllParameters G := fun φ => (packets φ).relations
  have unit (φ) (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G φ) :=
    (packets φ).unitary_of_origin (C := D) below src (extra.proper pureRows packets φ)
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

include prior

/-- The fourth degree is the only possible mixed stage below this bound. -/
theorem PadicCoPrinciples.belowFive (hd : N ≤ 5) (dual : 4 ≤ N → L.DualDimensions)
    (fourth : N = 5 → ∀ H : Index (Quadratic (localWeilGroup F)), H.degree = 4 →
      L.IsolatedDegree.{u,v,w,i,r,o,a,l₀} F C H) (le : G.degree ≤ N) :
    (L.row.componentClaims (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G := by
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  let A := L.row.componentClaims D
  have full : ∀ H : Index (Quadratic (localWeilGroup F)), H.degree < N → A.Conclusion H := by
    intro H
    refine (standardDescent (Quadratic (localWeilGroup F))).1.induction
      (C := fun J => J.degree < N → A.Conclusion J) H ?_
    intro J ih lt
    have lower : A.Below J := fun K hk => ih K hk (Nat.lt_trans hk lt)
    have loc : L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C J := by
      by_cases small : J.degree ≤ 3
      · exact rules.pureStep inputs lt.le small (fun _ => dual (by omega)) lower
      exact (rules.isolationStep inputs lt.le (by omega) lower (fourth (by omega) J (by omega))).2
    obtain ⟨source,finish⟩ := prior J lt lower loc.restricted loc.allRows
    obtain ⟨_,unit,doneJ⟩ := loc.finish source
    exact doneJ (finish unit)
  exact fun H lt => full H (Nat.lt_of_lt_of_le lt le)

/-- At the current degree only the selected key needs to be treated. -/
theorem PadicCoPrinciples.packetThroughFive (hd : N ≤ 5) (dual : 4 ≤ N → L.DualDimensions)
    (fourth : N = 5 → ∀ H : Index (Quadratic (localWeilGroup F)), H.degree = 4 →
      L.IsolatedDegree.{u,v,w,i,r,o,a,l₀} F C H) (le : G.degree ≤ N) (ψ : G.Param)
    (mixed : L.PureRange C G → ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.IsolationAt G ψ) :
    L.FirstPacket G ψ ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ →
        L.OriginAt.{u,v,w,i,r,o,a,l₀} F G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) := by
  have below := rules.belowFive inputs prior hd dual fourth le
  have P := rules.pureRange inputs le below
  have packet := P.atKey (le.trans hd) (mixed P)
  exact ⟨packet,packet.unitary_of_origin below⟩

end Langlands.Endoscopy.Classification.LocalSystem
