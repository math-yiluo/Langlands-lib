import Langlands.Endoscopy.Classification.ResidualKernel
import Langlands.Endoscopy.Classification.ResidualInductionProof

/-! # Evaluating ordered sums at a padded representative -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer Transfers
open CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}

private theorem realizes_of_geometry {s : A (B.P x).I} {Y : D.OrderedCuts x s}
    (G : Geometry Y) : Y.Realizes := by
  intro f hf t
  have e := Y.matchesSum_iff G hf (fun _ : Fin 1 => t)
  rw [MatchesSum, Fin.sum_univ_one, Fin.sum_univ_one, funext_iff] at e
  simp_rw [Y.targetVector_eq] at e
  exact e

namespace ProperInduction.MatrixChart
variable {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    {C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P}
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    {s : A (B.P p.residual).I}

namespace PrincipalDescent
variable (R : C.PrincipalDescent D s)

/-- Generation and detection hypotheses for using the upper ordered comparison
before the ambient ECR2 is available. -/
structure Evaluation : Prop where
  kernel : R.large.KernelRows
  sums : ∀ f, B.S.Support (B.P x) (pad p.keep s) f → R.large.PrincipalSum f

variable {R}

theorem Evaluation.of_image (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x (pad p.keep s))
    (hg : A.Generated) (hk : R.large.KernelRows) : R.Evaluation :=
  ⟨hk,fun _ hf => OrderedCuts.PrincipalSum.of_image A (realizes_of_geometry R.upper) hg hf⟩

variable [∀ z, Small.{a} (D.L z).Coset]

set_option maxHeartbeats 800000 in
/-- Transfer any matching sum to the lower distribution, linking only the
terms of a separately chosen principal sum. -/
theorem Evaluation.ordered (H : R.Evaluation)
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (lower : ∀ m, TensorRelation (B.packet p.residual) (D.E p.residual s) m)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) (pad p.keep s) f)
    {n : ℕ} {h : Fin n → (D.E x (pad p.keep s)).Tests}
    (hm : MatchesSum (D.E x (pad p.keep s)) f h) :
    ∑ j, (D.E x (pad p.keep s)).value (h j) =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.residualMap f) := by
  obtain ⟨m,t,he,ht⟩ := H.sums f hf
  have eq := ((R.large.matchesSum_iff R.upper hf h).mp hm).symm.trans he
  refine (H.kernel.sum_eq R.F.pos R.F.neg h t eq).trans ?_
  refine Eq.trans ?_ ((lower m).apply (C.residual_support hf) (R.descend hf t he))
  exact Finset.sum_congr rfl fun j _ => R.F.factors.value_eq (R.linked ind (t j) (ht j).1 (ht j).2)

end PrincipalDescent

variable [SecondCountableTopology (B.group p.residual).X]
    (M : B.ComponentAction x p.residual p.keep (p.ind T P))

set_option maxHeartbeats 800000 in
/-- The action of a padded class is scalar on each residual occurrence. -/
theorem action_pad (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (s : A (B.P p.residual).I) (f : B.S.Test (B.P x).group) :
    M.value (pad p.keep s) f =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.residualMap f) := by
  have es : (B.P x).family.centralRelations.mkQ (pad p.keep s + (B.P x).sArthur) =
      (B.P x).family.centralRelations.mkQ (pad p.keep (s + (B.P p.residual).sArthur)) := by
    rw [map_add, map_add, map_add, p.alignment.shift]
  unfold ComponentAction.value ECR.Spectrum.distribution
  rw [p.residual_kind]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet p.residual).toSupport j
  let z := s + (B.P p.residual).sArthur
  have e : (M.act j ((B.P x).family.centralRelations.mkQ (pad p.keep s + (B.P x).sArthur))).toLinearMap =
      B.sign p.residual j z • (1 : Module.End ℂ _) := by
    rw [es]
    exact LinearMap.ext fun v => M.residual j z v
  dsimp only
  rw [e, BaseChange.twistedDistribution_smul, BaseChange.twistedDistribution_one,
    LinearMap.smul_apply, smul_eq_mul]
  refine congrArg (B.sign p.residual j z * ·) ?_
  exact ((C.compatible ord).trace ord c f (M.adm c)).trans
    ((C.trace ord c.val f).symm.trans (C.residual_trace ord c.val f))

set_option maxHeartbeats 800000 in
theorem PrincipalDescent.Evaluation.action [∀ z, Small.{a} (D.L z).Coset]
    {R : C.PrincipalDescent D s} (H : R.Evaluation)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (lower : ∀ m, TensorRelation (B.packet p.residual) (D.E p.residual s) m)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) (pad p.keep s) f)
    {n : ℕ} {h : Fin n → (D.E x (pad p.keep s)).Tests}
    (hm : MatchesSum (D.E x (pad p.keep s)) f h) :
    ∑ j, (D.E x (pad p.keep s)).value (h j) = M.value (pad p.keep s) f := by
  rw [action_pad.{u,v,w,i,g,r,o,l} (B := B) (x := x) (p := p) (T := T) (P := P) M C ord s f]
  exact H.ordered ind lower hf hm

end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
