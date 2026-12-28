import Langlands.Endoscopy.Classification.ResidualWords
import Langlands.Endoscopy.Classification.WordReflection

/-! # Mixed rows for ordinary induction with no new good places -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Transfers SimultaneousTransfer ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}

namespace Transfers.Operators

/-- The word action inputs separate from the character comparisons.
Only positive presentations need reflection pairs. -/
structure InductionOperators (R : D.Operators) (x : Key K) : Prop where
  empty : R.EmptyGeometry x
  laws : ∀ q : B.Presentation x, R.ActionLaws q
  normalized : ∀ q : B.Presentation x, 0 < q.t → (R.model q).Normalized (B.group x)
  pairs : B.C.kind (B.P x).group = .evenO → ∀ q : B.Presentation x, 0 < q.t → R.SignedPairs q

theorem InductionOperators.of_products (geo : R.EmptyGeometry x)
    (unit : ∀ (q : B.Presentation x) c, R.NormalizedUnit q c)
    (ext : ∀ q : B.Presentation x, q.t = 0 → R.ResidualExtension q)
    (pos : ∀ q : B.Presentation x, 0 < q.t → (R.model q).Normalized (B.group x) ∧
      R.ProductTests q ∧ D.ECR2 q.residual ∧ (B.packet q.residual).ConstantOnFibers)
    (pairs : B.C.kind (B.P x).group = .evenO → ∀ q : B.Presentation x, 0 < q.t → R.SignedPairs q) :
    R.InductionOperators x := by
  refine ⟨geo,?_,fun q h => (pos q h).1,pairs⟩
  intro q
  rcases Nat.eq_zero_or_pos q.t with h|h
  · exact (ext q h).empty h (unit q)
  obtain ⟨_,t,e,k⟩ := pos q h
  exact t.laws (unit q) e k

theorem InductionOperators.of_count (geo : R.EmptyGeometry x)
    (unit : ∀ (q : B.Presentation x) c, R.NormalizedUnit q c)
    (ext : ∀ q : B.Presentation x, q.t = 0 → R.ResidualExtension q)
    (h : ∀ b, B.C.dualConj b = b → (B.P x).blocks.count b ≤ 1) : R.InductionOperators x :=
  of_products geo unit ext (fun q ht => (ht.ne' (q.empty_of_count h)).elim)
    (fun _ q ht => (ht.ne' (q.empty_of_count h)).elim)

end Transfers.Operators

namespace ProperInduction.MatrixChart
variable {p : B.ProperInduction x} {P : ParabolicModel (B.group x).X (p.Levi R.linear)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim (p.gl j))).X]
    [SecondCountableTopology (B.group p.residual).X]
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    {C : p.MatrixChart.{u,v,w,i,g,r,o,l} R.linear P}
    (H : C.Comparison.{u,v,w,i,g,r,o,a,l,b,c,d} D)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
include H hd

include ord in
/-- The lower determinant support handles the empty presentations directly. -/
theorem Comparison.normalizedTests [∀ z, Small.{a} (D.L z).Coset]
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (h₁ : D.ECR1 p.residual) (h₂ : D.ECR2 p.residual) (low : R.ALIR p.residual)
    (hy : B.DetSupport p.residual) {I : p.MatrixOfClasses} (U : p.Unmarked R.linear P I)
    (ha : (H.noGood.covered.decomposition U).Assigned)
    (ops : R.InductionOperators x) (move : C.WordReduction R) :
    R.NormalizedTests x C.residualValue := by
  have word := H.words ord ind h₂ low U ha ops.empty (fun q _ => ops.laws q) move
  refine ⟨word,ops.empty,ops.normalized,H.first ind h₁,ops.laws,?_⟩
  intro he
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) p.smaller,inferInstance,?_⟩
  intro q
  rcases Nat.eq_zero_or_pos q.t with ht|ht
  · intro z f hf
    rw [Operators.EmptyGeometry.value.{u,v,w,i,g,r,o,a} ops.empty ht (ops.laws q) z f,
      H.assigned ord U ha]
    apply H.even hy he
    rwa [map_add,ECR.Parameter.det_sArthur,add_zero]
  obtain ⟨χ,hz,hχ,hpair⟩ := ops.pairs he q ht
  exact hpair.vanish ((ops.laws q).descent (word.kernelTraces (central_det_evenO hd) q)) hχ

omit [SecondCountableTopology (B.group p.residual).X] in
/-- Preserve the residual function in the mixed tests, before choosing a component action. -/
theorem Comparison.mixed (hy : B.DetSupport p.residual)
    (t : R.SupportedTests x C.residualValue) : R.MixedTests x C.residualValue := by
  refine ⟨t.principal,t.ordered,fun q => ⟨t.descent hd q,t.splitting hd q⟩,t.intertwining,?_⟩
  intro he
  obtain ⟨hp,hr,hv⟩ := t.even he
  exact ⟨hp,hr,central_det_evenO hd he,H.even hy he,hv⟩

include ord in
/-- One normalized proper induction suffices, even if none of the self-dual
presentations has positive length. -/
theorem Comparison.selected (hy : B.DetSupport p.residual)
    (hn : P.Normalized (B.group x)) {I : p.MatrixOfClasses} (U : p.Unmarked R.linear P I)
    (t : R.SupportedTests x C.residualValue) : R.InducedRow p ∧ R.SelectedMixed x := by
  have adm : ∀ c : p.Class, IsAdmissible (p.ind R.linear P c) :=
    fun c => P.admissible_ind C.coords.compact (p.inducing_admissible R.linear c)
  let M := Covered.action.{u,v,w,i,g,max g r,o} (p := p) (T := R.linear) (P := P)
    H.noGood.covered U adm
  have tests : R.MixedTests x M.value := by
    rw [H.action ord M]
    exact H.mixed hd hy t
  exact ⟨Operators.MixedTests.induced (M := M) tests t.geometry hn,
    t.geometry,fun good => (@IsEmpty.false _ good.noProper p).elim,
    fun _ => .inr ⟨p,P,M,hn,tests⟩⟩

end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
