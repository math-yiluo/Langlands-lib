import Langlands.Endoscopy.Classification.WordPairs
import Langlands.Endoscopy.Classification.WordDegree

/-! # One-pair calculations for the remaining proper parameters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Packet Packet.BlockProjection SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Removal of one non-self-dual pair with the actual Arthur representatives. -/
structure ProperInduction.UnmarkedPair (q : B.ProperInduction x) : Prop where
  one : q.t = 1
  dual : ∀ j, B.C.dualConj (q.gl j) ≠ q.gl j
  bijective : Function.Bijective q.keep
  arthur : pad q.keep (B.P q.residual).sArthur = (B.P x).sArthur

theorem PairRemoval.unmarked (rem : B.PairRemoval x) (hp : B.Presents x)
    (ht : ¬ x.G.Tempered x.ψ) (hd : ¬ B.DistinctGood x) (hn : ¬ B.RepeatedSelfDual x) :
    ∃ q : B.ProperInduction x, q.UnmarkedPair := by
  obtain ⟨q,hq⟩ := rem.proper hp ht hd
  exact ⟨q,hq,fun j e => hn (q.repeated j e),⟨q.keep.injective,q.keep_surjective rem hn⟩,
    q.pad_arthur rem hn⟩

namespace Transfers.Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}

/-- One choice of parabolic. Marked induction uses just normalization. An
unmarked comparison can use a trace matrix or the span of linked pairs. -/
def SinglePair (R : D.Operators) (x : Key K) : Prop :=
  (∃ q : B.Presentation x, q.t = 1 ∧ (R.model q).Normalized (B.group x)) ∨
    ∃ q : B.ProperInduction x, q.UnmarkedPair ∧
      (R.OriginFormula.{u,v,w,i,g,r,o,a,l} q ∨
        ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r} ∧
          R.SpanningModel.{u,v,w,i,g,r,o,a,l} q)

variable {R : D.Operators}

theorem SinglePair.induction (h : R.SinglePair.{u,v,w,i,g,r,o,a,l} x) :
    R.OriginInduction.{u,v,w,i,g,r,o,a,l} x ∨
      ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r} ∧
        R.SpanningInduction.{u,v,w,i,g,r,o,a,l} x := by
  rcases h with ⟨q,hq,hm⟩ | ⟨q,_,ho | ⟨ord,hs⟩⟩
  · exact .inl (.inl ⟨q,hq.symm ▸ Nat.one_pos,hm⟩)
  · exact .inl (.inr ⟨q,ho⟩)
  · exact .inr ⟨ord,.inr ⟨q,hs⟩⟩

/-- If a marked factor is possible in the remaining range, the key must be
co-tempered. Otherwise select a pair without a new good slot. -/
theorem SinglePair.of_removal (rem : B.PairRemoval x) (hi : Function.Injective B.C.dualConj)
    (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ) (hd : ¬ B.DistinctGood x)
    (hu : x.G.CoTempered x.ψ ∨ ¬ ∃ q : B.Presentation x, 0 < q.t)
    (marked : x.G.CoTempered x.ψ → ∀ q : B.Presentation x, q.t = 1 →
      (R.model q).Normalized (B.group x))
    (other : ¬ B.RepeatedSelfDual x → ∀ q : B.ProperInduction x, q.UnmarkedPair →
      R.OriginFormula.{u,v,w,i,g,r,o,a,l} q ∨
        ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r} ∧
          R.SpanningModel.{u,v,w,i,g,r,o,a,l} q) : R.SinglePair.{u,v,w,i,g,r,o,a,l} x := by
  by_cases hn : B.RepeatedSelfDual x
  · obtain ⟨b,he,hb⟩ := hn
    obtain ⟨q,hq,_⟩ := rem.single hp ht hi he hb
    have hc := hu.resolve_right (fun h => h ⟨q,hq.symm ▸ Nat.one_pos⟩)
    exact .inl ⟨q,hq,marked hc q hq⟩
  obtain ⟨q,hq⟩ := rem.unmarked hp ht hd hn
  exact .inr ⟨q,hq,other hn q hq⟩

end Transfers.Operators
end PacketTable

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param}

theorem ParabolicAt.of_single
    (calcPair : ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (G.CoTempered ψ ∨ ¬ ∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t) →
      L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
        (L.row.ops G.extension).SinglePair.{u,v,w,i,u,max (u+1) r,o,a,l} (G.key ψ)) :
    L.ParabolicAt.{u,v,w,i,r,o,a,l} F G ψ := by
  intro ht hd hu
  obtain ⟨strings,src⟩ := calcPair ht hd hu
  exact ⟨strings,src.induction⟩

theorem ParabolicAt.of_catalog
    (charts : ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (G.CoTempered ψ ∨ ¬ ∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t) →
      let B := L.table G.extension
      let R := L.row.ops G.extension
      let x := G.key ψ
      L.row.InductionCatalog.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
        (G.CoTempered ψ → ∀ q : B.Presentation x, q.t = 1 → (R.model q).Normalized (B.group x)) ∧
        (¬ B.RepeatedSelfDual x → ∀ q : B.ProperInduction x, q.UnmarkedPair →
          R.OriginFormula.{u,v,w,i,u,max (u+1) r,o,a,l} q ∨
            ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} ∧
              R.SpanningModel.{u,v,w,i,u,max (u+1) r,o,a,l} q)) :
    L.ParabolicAt.{u,v,w,i,r,o,a,l} F G ψ := by
  apply ParabolicAt.of_single
  intro ht hd hu
  obtain ⟨cat,marked,other⟩ := charts ht hd hu
  obtain ⟨strings,_,remove⟩ := InductionCatalog.consequences F L.row cat
  obtain ⟨⟨A⟩,_,_,_,M,_⟩ := cat
  exact ⟨strings,.of_removal (remove _) (M.dual_involutive A).injective
    (L.presents _ _) ht hd hu marked other⟩

theorem ParabolicAt.of_charts
    (charts : ¬ G.Tempered ψ → ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      (G.CoTempered ψ ∨ ¬ ∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t) →
      L.row.InductionCatalog.{u,v,w,i,max (u+1) r,o,a} F G.extension ∧
        ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} ∧
        (L.row.ops G.extension).OnePairCharts.{u,v,w,i,max (u+1) r,o,a,l} (G.key ψ)) :
    L.ParabolicAt.{u,v,w,i,r,o,a,l} F G ψ := by
  intro ht hd hu
  obtain ⟨cat,ord,ch⟩ := charts ht hd hu
  obtain ⟨strings,_,remove⟩ := InductionCatalog.consequences F L.row cat
  exact ⟨strings,.inr ⟨ord,ch.spanning (L.presents _ _) ht hd (remove _)⟩⟩

end LocalSystem
end Langlands.Endoscopy.Classification
