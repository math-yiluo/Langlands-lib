import Langlands.Endoscopy.Classification.ResidualComparison
import Langlands.Endoscopy.Classification.WordDistribution

/-! # Supported word comparisons by removing GL pairs -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer Transfers ECR.Parabolic
open scoped Classical
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- A positive self-dual presentation consumes at least two copies of a fixed block. -/
theorem Presentation.empty_of_count {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (q : B.Presentation x)
    (h : ∀ b, B.C.dualConj b = b → (B.P x).blocks.count b ≤ 1) : q.t = 0 := by
  by_contra! hn
  let j : Fin q.t := ⟨0,Nat.pos_of_ne_zero hn⟩
  have h₁ : q.gl j ∈ Finset.univ.val.map q.gl := Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  have h₂ : q.gl j ∈ Finset.univ.val.map (B.C.dualConj ∘ q.gl) :=
    Multiset.mem_map.mpr ⟨j,Finset.mem_univ_val j,q.selfDual j⟩
  have h₃ := h _ (q.selfDual j)
  rw [q.blocks, Multiset.count_add, Multiset.count_add] at h₃
  have := Multiset.count_pos.mpr h₁
  have := Multiset.count_pos.mpr h₂
  omega

namespace ProperInduction.MatrixChart
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators)

/-- Move a positive word to a residual presentation. Only tests admitting one
matching product in the two principal images enter the trace comparison. -/
def WordReduction : Prop :=
  ∀ (q : B.Presentation x), 0 < q.t → ∀ z : q.Word,
    ∃ (q' : B.Presentation p.residual) (w : q'.Word),
      (B.P x).family.centralRelations.mkQ (pad p.keep (q'.component w)) =
        (B.P x).family.centralRelations.mkQ (q.component z) ∧
      ∀ f, D.OverlapTest x (q.component z + (B.P x).sArthur) f →
        R.value q z f = R.value q' w (C.residualMap f)

variable {C R}

theorem wordReduction_of_count (h : ∀ b, B.C.dualConj b = b → (B.P x).blocks.count b ≤ 1) :
    C.WordReduction R := fun q ht => (ht.ne' (q.empty_of_count h)).elim

namespace Comparison
variable [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    (H : C.Comparison.{u,v,w,i,g,r,o,a,l,b,c,d} D)
include H

private theorem generated {s : A (B.P x).I} {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) s f) :
    f ∈ Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t} := by
  obtain ⟨v,hv⟩ : ∃ v, pad p.keep v = s := ⟨_,H.noGood.pad_project s⟩
  subst s
  obtain ⟨_,A,hg,_⟩ := H.ordered v
  exact A.generates hg hf

private theorem lower_component {s : A (B.P x).I} {t : A (B.P p.residual).I}
    (he : (B.P x).family.centralRelations.mkQ (pad p.keep t) =
      (B.P x).family.centralRelations.mkQ s) :
    (B.P p.residual).family.centralRelations.mkQ (t + (B.P p.residual).sArthur) =
      (B.P p.residual).family.centralRelations.mkQ (project p.keep (s + (B.P x).sArthur)) := by
  apply p.inclusion.injective
  rw [p.inclusion.inclusion_mkQ, p.inclusion.inclusion_mkQ, H.noGood.pad_project,
    map_add, map_add, map_add, p.alignment.shift, he]

set_option maxHeartbeats 800000 in
theorem positive (move : C.WordReduction R) (low : R.ALIR p.residual)
    (q : B.Presentation x) (ht : 0 < q.t) (z : q.Word) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) (q.component z + (B.P x).sArthur) f) :
    R.value q z f = C.residualValue (q.component z + (B.P x).sArthur) f := by
  let s := q.component z + (B.P x).sArthur
  let F := (B.occurrenceForm p.residual (project p.keep s)).comp C.residualMap
  have le : Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t} ≤
      LinearMap.ker (R.wordDistribution q z - F) := by
    apply Submodule.span_le.mpr
    intro t h
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, sub_eq_zero, Operators.wordDistribution_apply]
    obtain ⟨q',w,he,cmp⟩ := move q ht z
    rw [cmp t h, ← (low.2 q' w (C.residualMap t)).1]
    dsimp only [F,LinearMap.comp_apply]
    rw [occurrenceForm_apply]
    unfold ECR.Spectrum.distribution
    rw [map_add, H.lower_component he, ← map_add]
  have e := LinearMap.mem_ker.mp (le (H.generated hf))
  rw [LinearMap.sub_apply, sub_eq_zero, Operators.wordDistribution_apply] at e
  exact e.trans (occurrenceForm_apply _ _ _ _)

variable [∀ z, Small.{a} (D.L z).Coset] [SecondCountableTopology (B.group p.residual).X]

set_option maxHeartbeats 1200000 in
theorem words (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (h₂ : D.ECR2 p.residual) (low : R.ALIR p.residual)
    {I : p.MatrixOfClasses} (U : p.Unmarked T P I)
    (ha : (H.noGood.covered.decomposition U).Assigned)
    (geo : R.EmptyGeometry x) (law : ∀ q : B.Presentation x, q.t = 0 → R.ActionLaws q)
    (move : C.WordReduction R) : R.WordComparisons x C.residualValue := by
  refine ⟨H.second ind h₂,?_⟩
  intro q z f s hf
  obtain ⟨n,h,hm⟩ := H.transfer s f hf
  refine ⟨n,h,hm,(H.second ind h₂ s f hf n h hm).trans (Eq.symm ?_)⟩
  rcases Nat.eq_zero_or_pos q.t with ht|ht
  · exact (Operators.EmptyGeometry.value.{u,v,w,i,g,r,o,a} geo ht (law q ht) z f).trans
      (H.assigned ord U ha s f)
  exact H.positive move low q ht z f hf

end Comparison
end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
