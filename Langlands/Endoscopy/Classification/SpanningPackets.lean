import Langlands.Endoscopy.Classification.FiveRows
import Langlands.Endoscopy.Classification.SpanningInduction

/-! # Packet relations and positivity with one selected parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Index Tempered Tempered.InducedLabels SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀

section Local
variable {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W))

/-- Isolation and the operator calculation on the whole group. -/
def WholeTests (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  (L.ops G.extension).WholeModel x ∧
    ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ Z.Comparisons (L.row.transfer G.extension)

end Local

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F)))

/-- Parabolic data only where neither tempered unitarity nor the earlier
fibre gives the positive forms on a co-tempered packet. -/
def SpanningAt (ψ : G.Param) : Prop :=
  G.CoTempered ψ → ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
      (L.row.ops G.extension).SpanningInduction.{u,v,w,i,u,max (u+1) r,o,a,l₀} (G.key ψ)

variable {F L G} {C : Comparisons (localWeilGroup F)} {ψ : G.Param}

theorem SpanningAt.of_charts
    (charts : G.CoTempered ψ → ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      L.row.InductionCatalog.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
        (L.row.ops G.extension).OnePairCharts.{u,v,w,i,max (u+1) r,o,a,l₀} (G.key ψ)) :
    L.SpanningAt.{u,v,w,i,r,o,a,l₀} F G ψ := by
  intro hc ht hd
  obtain ⟨cat,ch⟩ := charts hc ht hd
  obtain ⟨strings,_,remove⟩ := InductionCatalog.consequences F L.row cat
  exact ⟨strings,ch.spanning (L.presents _ _) ht hd (remove _)⟩

theorem WholeTests.isolationAt (h : L.WholeTests G ψ)
    (strings : L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension) : L.IsolationAt G ψ := by
  obtain ⟨E,ρ,M,_⟩ := strings
  exact ⟨M.pairedModels _,h⟩

theorem dualDimensions_of_strings
    (strings : ∀ K, L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F K) : L.DualDimensions := by
  intro K _ b
  obtain ⟨E,ρ,M,_⟩ := strings K
  have key : ∃ H : Index (Quadratic (localWeilGroup F)), H.extension = K := by
    cases K with
    | none => exact ⟨oddSO 0,rfl⟩
    | some e => exact ⟨.unitary e 0,rfl⟩
  obtain ⟨H,he⟩ := key
  exact (M.dual H he b).dim

theorem FirstPacket.unitary_of_spanning (P : L.FirstPacket G ψ)
    (below : (L.row.componentClaims C).Below G)
    (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ)
    (trace : ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r})
    (proper : L.SpanningAt.{u,v,w,i,r,o,a,l₀} F G ψ) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  apply P.unitary src
  intro hc ht hd
  obtain ⟨strings,span⟩ := proper hc ht hd
  exact LocalSystem.unitary_of_spanning.{u,v,w,i,max (u+1) r,o,a,l₀} below strings P.relations trace span

variable {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (inputs : L.PureRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)

include rules inputs prior

/-- At the selected key the trace formula enters only the positivity implication. -/
theorem PadicCoPrinciples.spanningThroughFive (hd : N ≤ 5) (dual : 4 ≤ N → L.DualDimensions)
    (fourth : N = 5 → ∀ H : Index (Quadratic (localWeilGroup F)), H.degree = 4 →
      L.IsolatedDegree.{u,v,w,i,r,o,a,l₀} F C H) (le : G.degree ≤ N) (ψ : G.Param)
    (mixed : L.PureRange C G → ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.IsolationAt G ψ) :
    L.FirstPacket G ψ ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ →
        ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} →
          L.SpanningAt.{u,v,w,i,r,o,a,l₀} F G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) := by
  have below := rules.belowFive inputs prior hd dual fourth le
  have pureRows := rules.pureRange inputs le below
  have packet := pureRows.atKey (le.trans hd) (mixed pureRows)
  exact ⟨packet,packet.unitary_of_spanning below⟩

end Langlands.Endoscopy.Classification.LocalSystem
