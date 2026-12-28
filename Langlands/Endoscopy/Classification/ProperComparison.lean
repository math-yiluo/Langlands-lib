import Langlands.Endoscopy.Classification.ProperExpansion

/-! # Endoscopic character identities from proper intertwining distributions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ}

/-- Principal transfer, constancy of matching ordered sums on shifted quotient
classes, and matching expansions for the words of proper presentations. -/
structure ProperComparison (R : D.Operators) (x : Key K)
    (H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ) : Prop where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = B.shiftedValues x H 0 h.val
  ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ (n : ℕ) (h : Fin n → (D.E x s).Tests),
    MatchesSum (D.E x s) f h → ∑ j, (D.E x s).value (h j) = B.shiftedValues x H s f
  intertwining : ∀ p : B.Presentation x, 0 < p.t → ∀ (z : p.Word) f,
    let s := p.component z + (B.P x).sArthur
    B.S.Support (B.P x) s f → ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests),
      MatchesSum (D.E x s) f h ∧ ∑ j, (D.E x s).value (h j) = R.value p z f

/-- A packet for the chosen transfer data and all proper presentations at the key. -/
structure ProperPacket (R : D.Operators) (x : Key K)
    (H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)) : Prop where
  values : B.PacketValues x (B.shiftedValues x H) Q
  unitary : ∀ j, (B.group x).Unitary (Q.label j)
  ecr1 : ECR.ECR1Statement Q (D.L x)
  ecr2 : ∀ s, ECR.ECR2Statement Q (D.E x s)
  compare : ∀ p : B.Presentation x, 0 < p.t →
    (∃ (M : R.ActionAt p) (d : M.Marking), R.Models p M ∧ d.Restricts ∧
      d.packet.Matches Q (Equiv.refl _) (AddEquiv.refl _)) ∧
    ∀ (z : p.Word) f, B.S.distribution (B.P x) Q (p.component z + (B.P x).sArthur) f =
      R.value p z f

namespace ProperComparison
variable (C : R.ProperComparison.{u,v,w,i,g,r,o,a} x H)
include C

theorem ordered_single (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) (h : (D.E x s).Tests) (hh : (D.E x s).Matches f h) :
    (D.E x s).value h = B.shiftedValues x H s f := by
  have hm : MatchesSum (D.E x s) f (fun _ : Fin 1 => h) := by
    simpa [MatchesSum, ECR.Endoscopic.Matches] using hh
  simpa using C.ordered s f hf 1 _ hm

theorem traces (p : B.Presentation x) (hp : 0 < p.t) (laws : R.ActionLaws p)
    (pairs : B.C.kind (B.P x).group = .evenO → R.SignedPairs p) :
    R.ProperTraces.{u,v,w,i,g,r,o,a} p H := by
  refine ⟨hp,laws,pairs,?_⟩
  intro z f hf
  obtain ⟨n,h,hh,hv⟩ := C.intertwining p hp z f hf
  have ha : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  simpa only [shiftedValues,add_assoc,ha,add_zero] using hv.symm.trans (C.ordered _ f hf n h hh)

/-- Finite generation in one proper presentation suffices for a common packet. -/
theorem exists_packet
    (laws : ∀ p : B.Presentation x, 0 < p.t → R.ActionLaws p)
    (pairs : B.C.kind (B.P x).group = .evenO → ∀ p : B.Presentation x, 0 < p.t → R.SignedPairs p)
    (unit : ∀ p : B.Presentation x, 0 < p.t → ∀ c : p.Class, IsUnitarizable (R.ind p c))
    (p : B.Presentation x) (hp : 0 < p.t)
    (gen : ∀ c : p.Class, Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule) :
    ∃ Q, R.ProperPacket.{u,v,w,i,g,r,o,a} x H Q := by
  have T := fun (q : B.Presentation x) (hq : 0 < q.t) =>
    traces.{u,v,w,i,g,r,o,a} C q hq (laws q hq) (fun he => pairs he q hq)
  obtain ⟨Q,hQ⟩ := (ProperTraces.exists_iff.{u,v,w,i,g,r,o,a} (T p hp) (unit p hp)).mpr gen
  exact ⟨Q,hQ,ProperTraces.packet_unitary.{u,v,w,i,g,r,o,a} (T p hp) (unit p hp) hQ,
    hQ.ecr1 (D := D) C.principal,hQ.ecr2 (D := D) (ordered_single.{u,v,w,i,g,r,o,a} C),
    fun q hq => ProperTraces.compare.{u,v,w,i,g,r,o,a} (T q hq) (unit q hq) hQ⟩

end ProperComparison
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
