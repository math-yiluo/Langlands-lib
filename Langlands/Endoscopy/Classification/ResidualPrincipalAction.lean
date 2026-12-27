import Langlands.Endoscopy.Classification.ResidualGenerators
import Langlands.Endoscopy.Classification.ComponentInductionProof
import Langlands.Endoscopy.Classification.LocalAubertProof

/-! # Principal descent for the action on parabolically induced representations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer
open scoped Classical
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]

/-- An ordinary GL slice of the ambient connected test. -/
def principalSlice (θ : Distribution (p.GLProduct T)) (h : B.S.ConnectedTest (B.P x).group) :
    B.S.ConnectedTest (B.P p.residual).group :=
  ⟨C.coords.descend θ h.val,fun z hz => C.coords.descend_zero C.components θ h.val z
    (fun y e => h.property y (fun hy => hz (e.mp hy)))⟩

/-- Transfer after taking the two constant terms and evaluating the exchanged
pair on the twisted side against the same GL rows as on the ordinary side. -/
structure PrincipalContraction where
  cycle : (D.gl x).Cycle (D.gl p.residual) C.outside (p.glModel T)
  I : Type g
  O : I → Distribution (p.GLProduct T)
  detects : Detected O C.theta
  matchRows : ∀ (b : SchwartzBruhat (D.gl x).glGroup.X) (h : B.S.ConnectedTest (B.P x).group),
    (D.L x).matching (D.L x).principal b h →
    ∃ E : PrincipalData.Cycle.Expansion C.outside (D.gl p.residual).glGroup,
      cycle.constant b = E.test ∧ ∀ j,
        (D.L p.residual).matching (D.L p.residual).principal
          (show SchwartzBruhat (D.gl p.residual).glGroup.X from
            Distribution.partialApplyFst (O j) E.contract) (C.principalSlice (O j) h)

namespace PrincipalContraction
variable {C D} (R : C.PrincipalContraction D)

set_option maxHeartbeats 800000 in
include R in
/-- Principal matches evaluate against the residual packet at the contracted test. -/
theorem residual (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (hy : D.ECR1 p.residual) (b : SchwartzBruhat (D.gl x).glGroup.X)
    (h : B.S.ConnectedTest (B.P x).group) (hm : (D.L x).matching (D.L x).principal b h) :
    (D.L x).extendedTheta b =
      B.S.distribution (B.P p.residual) (B.packet p.residual) 0 (C.residualMap h.val) := by
  obtain ⟨E,he,hr⟩ := R.matchRows b h hm
  let U := (D.gl p.residual).character
  let V := B.occurrenceForm p.residual 0
  let k := C.coords.constant h.val
  have eq : Distribution.tensor C.theta U E.contract = Distribution.tensor C.theta V k := by
    rw [Distribution.tensor_apply, Distribution.tensor_apply, ← sub_eq_zero, ← map_sub]
    apply R.detects
    intro j
    rw [map_sub, ← Distribution.tensor_apply, ← Distribution.tensor_apply,
      Distribution.tensor_fubini, Distribution.tensor_fubini, sub_eq_zero]
    exact (hy _ _ (hr j)).trans (B.occurrenceForm_apply p.residual 0
      (C.principalSlice (R.O j) h).val).symm
  have et := R.cycle.trace ind (p.glModel_admissible T) b 1 E (by rw [one_smul, he])
  rw [one_mul] at et
  refine et.trans (eq.trans ?_)
  rw [Distribution.tensor_fubini]
  exact B.occurrenceForm_apply p.residual 0 (C.residualMap h.val)

variable [SecondCountableTopology (B.group p.residual).X]
    (M : B.ComponentAction x p.residual p.keep (p.ind T P))

include R in
theorem action (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r}) (hy : D.ECR1 p.residual)
    (b : SchwartzBruhat (D.gl x).glGroup.X) (h : B.S.ConnectedTest (B.P x).group)
    (hm : (D.L x).matching (D.L x).principal b h) :
    (D.L x).extendedTheta b = M.value 0 h.val := by
  have e := action_pad.{u,v,w,i,g,r,o,l} (B := B) (x := x) (p := p) (T := T) (P := P) M C ord 0 h.val
  rw [map_zero] at e
  exact (R.residual ind hy b h hm).trans e.symm

set_option maxHeartbeats 800000 in
include R in
theorem ecr1 (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r}) (hy : D.ECR1 p.residual)
    (d : M.Marking) (ha : d.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)) :
    D.ECR1 x := by
  intro b h hm
  have e := (distribution_of_matches (B := B) ha 0 h.val).trans (d.distribution 0 h.val)
  exact (R.action M ord ind hy b h hm).trans e.symm

end PrincipalContraction
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
