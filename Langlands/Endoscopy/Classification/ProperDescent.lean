import Langlands.Endoscopy.Classification.ProperTracePacket

/-! # Descent from proper traces on the component quotient -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- Reindex the trace of a component action by the endoscopic representative. -/
def shiftedValues (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ) (s : A (B.P x).I) :=
  H ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))

namespace Transfers.Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ}

/-- A common function of the quotient class on the allowed components.
All comparisons here are internal to one proper induction. -/
structure ProperTraces (R : D.Operators) (p : B.Presentation x)
    (H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ) : Prop where
  positive : 0 < p.t
  laws : R.ActionLaws p
  pairs : B.C.kind (B.P x).group = .evenO → R.SignedPairs p
  trace : ∀ w : p.Word, ∀ f, B.S.Support (B.P x) (p.component w + (B.P x).sArthur) f →
    R.value p w f = H ((B.P x).family.centralRelations.mkQ (p.component w)) f

namespace ProperTraces
variable (T : R.ProperTraces.{u,v,w,i,g,r,o,a} p H)
include T

theorem central (he : B.C.kind (B.P x).group = .evenO) : (B.P x).family.det (z _) = 0 := by
  obtain ⟨_,hz,_⟩ := T.pairs he
  exact hz

theorem kernel (w : p.Word) (hw : p.componentHom (p.word w) = 1)
    (f : B.S.Test (B.P x).group) (hf : ∀ y, ¬ B.S.inIdentity (B.P x).group y → f.val y = 0) :
    R.value p w f = H 0 f := by
  have hs := p.support_kernel w hw (central.{u,v,w,i,g,r,o,a} T) f hf
  rw [p.componentHom_word] at hw
  have h : (B.P x).family.centralRelations.mkQ (p.component w) = 0 :=
    congrArg Multiplicative.toAdd hw
  rw [T.trace w f hs, h]

theorem descent : R.Descent p := by
  apply T.laws.descent
  intro U hu hi w w' hw hw'
  have hf := (B.group x).indicator_zero U hu hi
  exact (kernel.{u,v,w,i,g,r,o,a} T w hw _ hf).trans
    (kernel.{u,v,w,i,g,r,o,a} T w' (by rw [hw',map_one]) _ hf).symm

theorem lifted (L : Nonempty (R.Lists p)) :
    R.LiftedTraces.{u,v,w,i,g,r,o,a} p (B.shiftedValues x H) := by
  refine ⟨T.positive,descent.{u,v,w,i,g,r,o,a} T,L,T.pairs,?_⟩
  intro s f hf
  obtain ⟨w,hw⟩ := p.word_lifts ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
  refine ⟨w,hw,?_⟩
  have hs : B.S.Support (B.P x) (p.component w + (B.P x).sArthur) f := by
    intro he
    have e : (B.P x).family.det (p.component w) = (B.P x).family.det (s + (B.P x).sArthur) :=
      congrArg ((B.P x).family.evenDet (central.{u,v,w,i,g,r,o,a} T he)) hw
    have h : p.component w + (B.P x).sArthur ∈ (B.P x).family.plus ↔
        s ∈ (B.P x).family.plus := by
      change (B.P x).family.det _ = 0 ↔ (B.P x).family.det _ = 0
      rw [map_add,e,map_add,ECR.Parameter.det_sArthur,add_zero,add_zero]
    rw [h]
    exact hf he
  rw [T.trace w f hs, hw]
  rfl

/-- Finite generation and invariant positive forms suffice for one
presentation, without information about the target packet. -/
theorem of_finite
    (gen : ∀ c : p.Class, Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule)
    (unitary : ∀ c : p.Class, IsUnitarizable (R.ind p c)) :
    R.LiftedTraces.{u,v,w,i,g,r,o,a} p (B.shiftedValues x H) := by
  apply lifted.{u,v,w,i,g,r,o,a} T
  choose L hl using fun c : p.Class => (B.group x).constituents_of_unitary
    (R.ind p c) (R.adm p c) (gen c) (unitary c)
  let empty : LocalGroup.ConstituentList.{g,max g r} (B.group x) := ⟨0,Fin.elim0⟩
  let U := Function.extend (fun c : p.Class => c.val) L (fun _ => empty)
  have hu (c : p.Class) : U c.val = L c :=
    Subtype.val_injective.extend_apply L (fun _ => empty) c
  have hU (c : p.Class) : (U c.val).Splits (R.ind p c) := by rw [hu]; exact hl c
  exact ⟨{
    summand := fun π => ULift.{o} (Fin (U π).length)
    label := fun π j => (U π).label j.down
    splitting := fun c => (hU c).lift.some }⟩

end ProperTraces
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
