import Langlands.Endoscopy.Classification.FreshBlocks
import Langlands.Endoscopy.Classification.ReflectionDescent
import Langlands.Endoscopy.Classification.MixedGenerators

/-! # A marked induction computed by a chosen word at each representative -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

namespace Presentation
variable (p)

/-- Apply the Arthur shift before lifting the representative. -/
def shiftedWord (s : A (B.P x).I) : p.Word :=
  ⟨(p.signedLift (s + (B.P x).sArthur)).2, project p.keep (s + (B.P x).sArthur)⟩

theorem shiftedWord_class (s : A (B.P x).I) :
    (B.P x).family.centralRelations.mkQ (p.component (p.shiftedWord s)) =
      (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur) := by
  have hw := p.componentHom_word (p.shiftedWord s)
  change p.componentHom (p.signedLift (s + (B.P x).sArthur)) = _ at hw
  rw [componentHom_signedLift] at hw
  exact congrArg Multiplicative.toAdd hw.symm

theorem shiftedWord_det (hz : (B.P x).family.det (z _) = 0) (s : A (B.P x).I) :
    (B.P x).family.det (p.component (p.shiftedWord s)) = (B.P x).family.det s := by
  have he := congrArg ((B.P x).family.evenDet hz) (p.shiftedWord_class s)
  change (B.P x).family.det _ = (B.P x).family.det (s + (B.P x).sArthur) at he
  rwa [map_add,ECR.Parameter.det_sArthur,add_zero] at he

end Presentation

namespace Transfers.Operators

/-- This function is defined before choosing splittings or identifying the target packet. -/
def markedValue (R : D.Operators) (p : B.Presentation x) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) : ℂ := R.value p (p.shiftedWord s) f

theorem Models.markedValue {M : R.ActionAt p} (h : R.Models p M) : R.markedValue p = M.value := by
  funext s f
  unfold Operators.markedValue
  rw [← h.shifted_value]
  unfold ComponentAction.value
  have hs : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  simp only [add_assoc,hs,add_zero,p.shiftedWord_class]

theorem Models.independent [SecondCountableTopology (B.group x).X]
    {M N : R.ActionAt p} (hm : R.Models p M) (hn : R.Models p N) (m : M.Marking) (n : N.Marking) :
    m.packet.Matches n.packet (Equiv.refl _) (AddEquiv.refl _) := by
  apply (packetDetermination B x m.packet n.packet).1.mp
  intro s f
  rw [m.distribution,n.distribution,← hm.markedValue,← hn.markedValue]

theorem Descent.markedPacket (desc : R.Descent p) (lists : R.Lists p) :
    ∃ (M : R.ActionAt p) (d : M.Marking), R.Models p M ∧ d.Restricts ∧
      ∀ s f, B.S.distribution (B.P x) d.packet s f = R.markedValue p s f := by
  obtain ⟨M,h⟩ := desc.models lists
  obtain ⟨d⟩ := M.marking
  exact ⟨M,d,h,d.restricts,fun s f => by rw [d.distribution,h.markedValue]⟩

theorem Descent.marked_word (desc : R.Descent p) (z : p.Word) (f : B.S.Test (B.P x).group) :
    R.value p z f = R.markedValue p (p.component z + (B.P x).sArthur) f := by
  have he : p.componentHom (p.word z) =
      p.componentHom (p.word (p.shiftedWord (p.component z + (B.P x).sArthur))) := by
    rw [p.componentHom_word,p.componentHom_word,p.shiftedWord_class,add_assoc,
      show (B.P x).sArthur + (B.P x).sArthur = 0 from funext fun _ => CharTwo.add_self_eq_zero _,
      add_zero]
  unfold markedValue value
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [selfMap_eq_pairedOp,selfMap_eq_pairedOp,desc.constant _ _ _ he]

end Transfers.Operators
end

namespace Transfers.Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

theorem Descent.marked_even (desc : R.Descent p) (pairs : R.SignedPairs p)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.OnComponent ((B.P x).family.det s + 1) f) : R.markedValue p s f = 0 := by
  obtain ⟨χ,hz,hχ,pair⟩ := pairs
  exact pair.vanish desc hχ (p.shiftedWord s) f (by rwa [p.shiftedWord_det hz s])

/-- Compare ordered transfers and the other positive presentations to a
single prescribed trace, without choosing a decomposition. -/
structure MarkedComparisons (R : D.Operators) (p : B.Presentation x) : Prop where
  charts : ∀ s, ∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x s),
    Geometry Y ∧ Y.KernelRows ∧ A.Generated
  pairs : ∀ s f, D.OverlapTest x s f → ∃ h, (D.E x s).Matches f h ∧
    (D.E x s).value h = R.markedValue p s f
  other : ∀ q : B.Presentation x, q ≠ p → 0 < q.t → ∀ (z : q.Word) f,
    let s := q.component z + (B.P x).sArthur
    D.OverlapTest x s f → R.value q z f = R.markedValue p s f

theorem MarkedComparisons.overlap [SecondCountableTopology (B.group x).X]
    (H : R.MarkedComparisons.{u,v,w,i,g,r,o,a,b,c,d} p) (ht : 0 < p.t)
    (ops : R.InductionOperators x) (desc : R.Descent p) :
    R.OverlapComparisons.{u,v,w,i,g,r,o,a,b,c,d} x (R.markedValue p) := by
  refine ⟨ops,H.charts,H.pairs,?_,fun he => ⟨lt_of_le_of_lt (Nat.zero_le _) (p.proper ht).smaller,
    inferInstance,desc.marked_even (ops.pairs he p ht)⟩⟩
  intro q hq z f s hf
  by_cases e : q = p
  · subst q
    exact desc.marked_word z f
  exact H.other q e hq z f hf

theorem Models.route [SecondCountableTopology (B.group x).X] {M : R.ActionAt p} (h : R.Models p M)
    (d₀ : M.Marking) (ha : d₀.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _))
    (ht : 0 < p.t) (ops : R.InductionOperators x) (desc : R.Descent p)
    (principal : ∀ f t, (D.L x).matching (D.L x).principal f t → (D.L x).extendedTheta f = M.value 0 t.val)
    (later : (∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      R.MarkedComparisons.{u,v,w,i,g,r,o,a,b,c,d} p) :
    R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x (R.markedValue p) := by
  refine ⟨.inr ⟨p,ht,M,d₀,ha,h.markedValue⟩,?_,fun first => (later first).overlap ht ops desc⟩
  rw [h.markedValue]
  exact principal

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
