import Langlands.Endoscopy.Classification.ResidualStage
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Comparing isolated and marked traces on generating tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open HarmonicAnalysis Packet SimultaneousTransfer CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

/-- The function at the top is specified by an isolation or by a marking of one
positive induction, with its occurrences identified with the chosen table. -/
def ConstructedTrace (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop :=
  (B.DistinctGood x ∧ ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ F = Z.normalized) ∨
    ∃ (p : B.Presentation x) (_ : 0 < p.t) (M : R.ActionAt p) (d : M.Marking),
      d.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _) ∧ F = M.value

theorem ConstructedTrace.value (h : R.ConstructedTrace x F) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) : B.S.distribution (B.P x) (B.packet x) s f = F s f := by
  rcases h with ⟨_,Z,E,ha,rfl⟩ | ⟨p,ht,M,d,ha,rfl⟩
  · exact (distribution_of_matches (B := B) ha s f).trans (E.distribution s f)
  · exact (distribution_of_matches (B := B) ha s f).trans (d.distribution s f)

theorem ConstructedTrace.positive (h : R.ConstructedTrace x F) (hn : ¬ B.DistinctGood x) :
    ∃ p : B.Presentation x, 0 < p.t := by
  obtain ⟨p,hp,_⟩ := h.resolve_left fun e => hn e.1
  exact ⟨p,hp⟩

/-- One pair per generator, with positive words compared only on the same generators. -/
structure OverlapComparisons (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop where
  operators : R.InductionOperators x
  charts : ∀ s, ∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x s),
    Geometry Y ∧ Y.KernelRows ∧ A.Generated
  pairs : ∀ s f, D.OverlapTest x s f → ∃ h, (D.E x s).Matches f h ∧ (D.E x s).value h = F s f
  positive : ∀ p : B.Presentation x, 0 < p.t → ∀ (z : p.Word) f,
    let s := p.component z + (B.P x).sArthur
    D.OverlapTest x s f → R.value p z f = F s f
  even : B.C.kind (B.P x).group = .evenO → 0 < x.G.degree ∧ (B.group x).haar.Regular ∧
    ∀ s f, B.S.OnComponent ((B.P x).family.det s + 1) f → F s f = 0

/-- A separate principal comparison permits all ordered comparisons to use
principal identities up to and including the degree of the parameter. -/
structure TraceRoute (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop where
  source : R.ConstructedTrace x F
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h → (D.L x).extendedTheta f = F 0 h.val
  tests : (∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
    R.OverlapComparisons.{u,v,w,i,g,r,o,a,b,c,d} x F

theorem TraceRoute.first (h : R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x F) : D.ECR1 x :=
  fun f t hm => (h.principal f t hm).trans (h.source.value 0 t.val).symm

open private on_span from Langlands.Endoscopy.Classification.ResidualGenerators

namespace OverlapComparisons
variable (T : R.OverlapComparisons.{u,v,w,i,g,r,o,a,b,c,d} x F) (S : R.ConstructedTrace x F)
    (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y)
include T S

private theorem overlap (s : A (B.P x).I) : OrderedCuts.OnOverlap D x s (B.occurrenceForm x s) := by
  intro f hf
  obtain ⟨h,hm,e⟩ := T.pairs s f hf
  exact ⟨h,hm,e.trans ((S.value s f).symm.trans (B.occurrenceForm_apply x s f).symm)⟩

include first in
theorem ordered : D.OrderedCharacter x (B.packet x) := by
  refine ⟨?_,?_,fun he s f hf => (S.value s f).trans ((T.even he).2.2 s f hf)⟩
  · intro s f hf
    obtain ⟨Y,A,geo,_,gen⟩ := T.charts s
    obtain ⟨n,h,e,_⟩ := on_span geo (T.overlap S s) (A.generates gen hf) 1
    rw [one_smul] at e
    exact ⟨n,h,(Y.matchesSum_iff geo hf h).mpr e⟩
  intro s f hf n h hm
  obtain ⟨Y,A,geo,hk,gen⟩ := T.charts s
  have deg := ((localFactors B).2.2 D x s).1
  have hp := first (D.choice x s).pos.key (deg ▸ Nat.le_add_right _ _)
  have hn := first (D.choice x s).neg.key (deg ▸ Nat.le_add_left _ _)
  exact (hk.of_overlap geo hp hn A gen (T.overlap S s) hf hm).trans (B.occurrenceForm_apply x s f)

theorem positive_value (p : B.Presentation x) (ht : 0 < p.t) (z : p.Word)
    (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) (p.component z + (B.P x).sArthur) f) :
    R.value p z f = F (p.component z + (B.P x).sArthur) f := by
  let s := p.component z + (B.P x).sArthur
  obtain ⟨_,A,_,_,gen⟩ := T.charts s
  have le : Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t} ≤
      LinearMap.ker (R.wordDistribution p z - B.occurrenceForm x s) := by
    apply Submodule.span_le.mpr
    intro t h
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, sub_eq_zero, wordDistribution_apply, T.positive p ht z t h,
      occurrenceForm_apply,S.value]
  have e := LinearMap.mem_ker.mp (le (A.generates gen hf))
  rw [LinearMap.sub_apply, sub_eq_zero, wordDistribution_apply, occurrenceForm_apply, S.value] at e
  exact e

include first in
theorem words : R.WordComparisons x F := by
  have H := T.ordered S first
  refine ⟨fun s f hf n h hm => (H.ordered s f hf n h hm).trans (S.value s f),?_⟩
  intro p z f s hf
  obtain ⟨n,h,hm⟩ := H.transfer s f hf
  refine ⟨n,h,hm,((H.ordered s f hf n h hm).trans (S.value s f)).trans (Eq.symm ?_)⟩
  rcases Nat.eq_zero_or_pos p.t with ht | ht
  · exact (EmptyGeometry.value.{u,v,w,i,g,r,o,a} T.operators.empty ht (T.operators.laws p) z f).trans
      (S.value s f)
  exact T.positive_value S p ht z f hf

end OverlapComparisons

theorem TraceRoute.normalized (h : R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x F)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) : R.NormalizedTests x F := by
  have T := h.tests first
  have ops := T.operators
  have words := T.words h.source first
  refine ⟨words,ops.empty,ops.normalized,h.principal,ops.laws,?_⟩
  intro he
  obtain ⟨deg,reg,vanish⟩ := T.even he
  refine ⟨deg,reg,?_⟩
  intro p
  rcases Nat.eq_zero_or_pos p.t with ht | ht
  · intro z f hf
    rw [EmptyGeometry.value.{u,v,w,i,g,r,o,a} ops.empty ht (ops.laws p) z f,h.source.value]
    apply vanish
    rwa [map_add,ECR.Parameter.det_sArthur,add_zero]
  obtain ⟨χ,hz,hχ,hpair⟩ := ops.pairs he p ht
  exact hpair.vanish ((ops.laws p).descent (words.kernelTraces (central_det_evenO hd) p)) hχ

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
