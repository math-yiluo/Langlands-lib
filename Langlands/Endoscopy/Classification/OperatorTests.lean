import Langlands.Endoscopy.Classification.WholeIsolation
import Langlands.Endoscopy.Classification.GeneralStepProof

/-! # Recovering the packet from comparisons of operators -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace Presentation

/-- The word whose shifted component is the prescribed representative. -/
def wholeWord (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) :
    (whole B x).Word := ⟨1,s + (B.P x).sArthur⟩

@[simp] theorem wholeWord_component (s : A (B.P x).I) :
    (whole B x).component (wholeWord B x s) = s + (B.P x).sArthur := whole_component _

theorem wholeWord_shift (s : A (B.P x).I) :
    (whole B x).component (wholeWord B x s) + (B.P x).sArthur = s := by
  rw [wholeWord_component, add_assoc]
  have h : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  rw [h, add_zero]

end Presentation

namespace Transfers.Operators
open Presentation
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- The reference values in the comparisons are traces for the identity parabolic. -/
def OperatorTests (x : Key K) : Prop :=
  R.MixedTests x (fun s => R.value (whole B x) (wholeWord B x s))

variable {R} {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

open private MixedTests.supported from Langlands.Endoscopy.Classification.GeneralStepProof

theorem MixedTests.operatorTests (T : R.MixedTests x F) : R.OperatorTests x := by
  have eq (s : A (B.P x).I) (f : B.S.Test (B.P x).group) (hs : B.S.Support (B.P x) s f) :
      F s f = R.value (whole B x) (wholeWord B x s) f := by
    simpa only [wholeWord_shift] using MixedTests.supported T (whole B x) (wholeWord B x s) f
      (by rwa [wholeWord_shift])
  refine ⟨?_,?_,T.descent,T.intertwining,?_⟩
  · intro f h hm
    exact (T.principal f h hm).trans (eq 0 _ (fun _ => ⟨fun _ => h.property,
      fun hn => (hn ((B.P x).family.plus.zero_mem)).elim⟩))
  · intro s f hs n h hm
    exact (T.ordered s f hs n h hm).trans (eq _ _ hs)
  intro he
  obtain ⟨hp,hr,hz,_,hv⟩ := T.even he
  refine ⟨hp,hr,hz,fun s f hf => hv (whole B x) (wholeWord B x s) f ?_,hv⟩
  rwa [wholeWord_component, map_add, ECR.Parameter.det_sArthur, add_zero]

private theorem value_eq_trace (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) :
    R.value p z f = (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * R.traceSum p z f := by
  unfold value traceSum
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  let c := (B.packet p.residual).toSupport j
  let A := Character.finiteRankIntegratedAction (B.group x).haar (R.ind p c) (R.adm p c) f
  let T := (R.selfMap p z c).toLinearMap
  exact (BaseChange.twistedDistribution_apply (B.group x).haar (R.ind p c) (R.adm p c) T f).trans
    (FiniteRankEnd.trace_comp_of_hasNoetherianRange A.val A.property T).symm

open private WholeModel.split from Langlands.Endoscopy.Classification.WholeIsolation

/-- The identity calculation requires no hypotheses on proper presentations. -/
theorem WholeModel.value (H : R.WholeModel x) (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    R.value (whole B x) (wholeWord B x s) f = B.S.distribution (B.P x) (B.packet x) s f := by
  have act : R.Acts (whole B x) (wholeCounts B x) := by
    intro u j c ι y
    rw [whole_component]
    exact H.selfMap u j.1 (ι y)
  obtain ⟨S⟩ := WholeModel.split H
  rw [value_eq_trace, R.traceSum_eq_of_acts _ _ S act, wordCharacter_apply, wholeWord_component]
  rfl

theorem OperatorTests.packet (T : R.OperatorTests x) (H : R.WholeModel x) :
    R.MixedTests x (B.S.distribution (B.P x) (B.packet x)) := by
  have eq : (fun s => R.value (whole B x) (wholeWord B x s)) =
      B.S.distribution (B.P x) (B.packet x) := funext fun s => funext (H.value s)
  rw [← eq]
  exact T

/-- A candidate packet whose values satisfy the comparisons is forced to match. -/
theorem MixedTests.matches (T : R.MixedTests x F) (H : R.WholeModel x)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (hv : ∀ s f, B.S.distribution (B.P x) Q s f = F s f) :
    Q.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _) :=
  (T.operatorTests.packet H).determines (fun _ _ => rfl) Q F T hv

theorem OperatorTests.relations (T : R.OperatorTests x) (H : R.WholeModel x) :
    D.ECR1 x ∧ D.ECR2 x ∧ R.ALIR x ∧ B.EvenAction x ∧ (B.packet x).ConstantOnFibers := by
  have tp := T.packet H
  obtain ⟨he,hf,ha⟩ := tp.relations (fun _ _ => rfl)
  exact ⟨he,hf,ha,tp.action (fun _ _ => rfl),H.constantOnFibers⟩

end Transfers.Operators
end PacketTable
end Langlands.Endoscopy.Classification
