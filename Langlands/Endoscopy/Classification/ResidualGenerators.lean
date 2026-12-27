import Langlands.Endoscopy.Classification.ResidualEvaluation

/-! # Extending ordered evaluations from individual overlap tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer Transfers
open CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I}

/-- The normalized occurrence sum as a linear form on the full test space. -/
def occurrenceForm (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) :
    Distribution (B.group x).X :=
  ((↑(B.C.kind (B.P x).group).index : ℂ)⁻¹) •
    ∑ j, B.sign x j (s + (B.P x).sArthur) • (B.group x).theta ((B.packet x).label j)

theorem occurrenceForm_apply (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) :
    B.occurrenceForm x s f = B.S.distribution (B.P x) (B.packet x) s f := by
  simp only [occurrenceForm, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

namespace Transfers.OrderedCuts
variable {Y : D.OrderedCuts x s} {F : Distribution (B.group x).X}

/-- For each overlap test it suffices to evaluate one matching pair. -/
def OnOverlap (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I)
    (F : Distribution (B.group x).X) : Prop := ∀ f, D.OverlapTest x s f →
      ∃ t, (D.E x s).Matches f t ∧ (D.E x s).value t = F f

private def scaled (z : ℂ) (t : (D.E x s).Tests) : (D.E x s).Tests :=
  (⟨z • (show SchwartzBruhat (B.Y.group (D.E x s).split.pos.param.group).X from t.1.val),
    fun p hp => (congrArg (z * ·) (t.1.property p hp)).trans (mul_zero _)⟩, t.2)

private theorem scaled_vector (Y : D.OrderedCuts x s) (z : ℂ) (t : (D.E x s).Tests) :
    Y.targetVector (scaled z t) = z • Y.targetVector t := by
  have e : splitTensor (scaled z t) = z • splitTensor t := by
    ext ⟨a,b⟩
    exact mul_assoc z (t.1.val.val a) (t.2.val.val b)
  funext δ
  exact (congrArg (target Y δ) e).trans (map_smul _ z _)

private theorem scaled_value (z : ℂ) (t : (D.E x s).Tests) :
    (D.E x s).value (scaled z t) = z * (D.E x s).value t := by
  let P := (D.E x s).split.pos.param
  let L := (D.E x s).posPacket
  have e (f : B.S.ConnectedTest P.group) :
      B.S.connectedValue P L f = Generic.tableStable B P L f.val := by
    simp only [Generic.tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rfl
  unfold ECR.Endoscopic.value
  rw [e, e t.1]
  change Generic.tableStable B P L (z • (show SchwartzBruhat (B.Y.group P.group).X from t.1.val)) *
    B.S.connectedValue _ _ t.2 = _
  rw [map_smul, smul_eq_mul, mul_assoc]

private theorem on_span (geo : Geometry Y) (cmp : OnOverlap D x s F)
    {f : SchwartzBruhat (B.group x).X}
    (hf : f ∈ Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t}) :
    ∀ z : ℂ, ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests),
      Y.sourceVector (z • f) = ∑ j, Y.targetVector (h j) ∧
        ∑ j, (D.E x s).value (h j) = F (z • f) := by
  induction hf using Submodule.span_induction with
  | mem t ht =>
    intro z
    obtain ⟨k,hk,ek⟩ := cmp t ht
    have e := (Y.matchesSum_iff geo ht.1 (fun _ : Fin 1 => k)).mp (by
      rw [MatchesSum, Fin.sum_univ_one]
      exact hk)
    rw [Fin.sum_univ_one] at e
    refine ⟨1,fun _ => scaled z k,?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one, scaled_value, scaled_vector, ← e, ek, map_smul]
    exact ⟨funext fun δ => map_smul (source Y δ) z t,rfl⟩
  | zero =>
    intro z
    refine ⟨0,Fin.elim0,?_⟩
    simp only [smul_zero, Finset.univ_eq_empty, Finset.sum_empty, map_zero, and_true]
    exact funext fun δ => map_zero (source Y δ)
  | add t u _ _ ht hu =>
    intro z
    obtain ⟨n,h,eh,vh⟩ := ht z
    obtain ⟨m,k,ek,vk⟩ := hu z
    refine ⟨n+m,Fin.append h k,?_⟩
    rw [Fin.sum_univ_add, Fin.sum_univ_add, smul_add, map_add]
    simp only [Fin.append_left, Fin.append_right, ← eh, ← ek, vh, vk, and_true]
    exact funext fun δ => map_add (source Y δ) _ _
  | smul c t _ ht =>
    intro z
    rw [← mul_smul]
    exact ht (z*c)

/-- Extend from one witness per generator to every matching sum. -/
theorem KernelRows.of_overlap (H : Y.KernelRows) (geo : Geometry Y)
    (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key)
    (A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s) (hg : A.Generated)
    (cmp : OnOverlap D x s F) {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f)
    {n : ℕ} {h : Fin n → (D.E x s).Tests} (hm : MatchesSum (D.E x s) f h) :
    ∑ j, (D.E x s).value (h j) = F f := by
  obtain ⟨m,k,ek,vk⟩ := on_span geo cmp (A.generates hg hf) 1
  rw [one_smul] at ek vk
  exact (H.sum_eq hp hn h k (((Y.matchesSum_iff geo hf h).mp hm).symm.trans ek)).trans vk

theorem KernelRows.tensorRelation (H : Y.KernelRows) (geo : Geometry Y)
    (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key)
    (A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s) (hg : A.Generated)
    (e : ECR.ECR2Statement (B.packet x) (D.E x s)) (m : ℕ) :
    TensorRelation (B.packet x) (D.E x s) m := by
  unfold TensorRelation
  split
  · exact e
  intro f hf h hm
  rw [← occurrenceForm_apply]
  refine H.of_overlap geo hp hn A hg ?_ hf hm
  rintro t ⟨ht,k,hk,_⟩
  exact ⟨k,hk,(e t ht k hk).trans (B.occurrenceForm_apply x s t).symm⟩

end Transfers.OrderedCuts
end

namespace ProperInduction.MatrixChart.PrincipalDescent
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    {C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P}
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X] [∀ z, Small.{a} (D.L z).Coset]
    {s : A (B.P p.residual).I} (R : C.PrincipalDescent D s)

set_option maxHeartbeats 800000 in
include R in
/-- On overlap generators the sent pair is itself a single lower match. -/
theorem on_overlap (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (lower : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual s)) :
    OrderedCuts.OnOverlap D x (pad p.keep s)
      ((B.occurrenceForm p.residual s).comp C.residualMap) := by
  rintro f ⟨hf,t,ht,hp,hn⟩
  refine ⟨t,ht,?_⟩
  have hm := R.descend hf (fun _ : Fin 1 => t) (by
    apply (R.large.matchesSum_iff R.upper hf _).mp
    rw [MatchesSum, Fin.sum_univ_one]
    exact ht)
  rw [MatchesSum, Fin.sum_univ_one] at hm
  rw [LinearMap.comp_apply, occurrenceForm_apply, R.F.factors.value_eq (R.linked ind t hp hn)]
  exact lower _ (C.residual_support hf) _ hm

set_option maxHeartbeats 800000 in
/-- Only the single-pair character relation is used at the residual key. -/
theorem action_of_overlap [SecondCountableTopology (B.group p.residual).X]
    (M : B.ComponentAction x p.residual p.keep (p.ind T P))
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (lower : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual s))
    (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x (pad p.keep s))
    (hg : A.Generated) (hk : R.large.KernelRows)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) (pad p.keep s) f)
    {n : ℕ} {h : Fin n → (D.E x (pad p.keep s)).Tests}
    (hm : MatchesSum (D.E x (pad p.keep s)) f h) :
    ∑ j, (D.E x (pad p.keep s)).value (h j) = M.value (pad p.keep s) f := by
  have e := hk.of_overlap R.upper R.F.pos R.F.neg A hg (R.on_overlap ind lower) hf hm
  rw [LinearMap.comp_apply, occurrenceForm_apply] at e
  exact e.trans (action_pad.{u,v,w,i,g,r,o,l} (B := B) (x := x) (p := p) (T := T) (P := P)
    M C ord s f).symm

end ProperInduction.MatrixChart.PrincipalDescent
end Langlands.Endoscopy.Classification.PacketTable
