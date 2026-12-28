import Langlands.Endoscopy.Classification.ProperDescent

/-! # Finite generation across proper presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    {J : Type o} [Fintype J] {label : J → (B.group x).Irr.{g,max g r}}

/-- An unsigned finite character sum for the value at the identity class,
tested only on the identity component. -/
def UnitCharacters (B : PacketTable.{u,v,w,i,g,max g r,o} K) (x : Key K)
    (H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ)
    {J : Type o} [Fintype J] (label : J → (B.group x).Irr.{g,max g r}) : Prop :=
  ∀ f : (B.group x).IdentityTest, (↑(B.C.kind (B.P x).group).index : ℂ) * H 0 f.val =
    ∑ j, (B.group x).theta (label j) f.val

theorem PacketValues.unitCharacters (h : B.PacketValues x (B.shiftedValues x H) Q) :
    B.UnitCharacters.{u,v,w,i,g,r,o} x H Q.label := by
  intro f
  have hs : B.S.Support (B.P x) (0 + (B.P x).sArthur) f.val :=
    (B.S.support_shift _ _ _).mpr (fun _ =>
      ⟨fun _ => f.property, fun hn => (hn ((B.P x).family.plus.zero_mem)).elim⟩)
  have he := B.S.distribution_shift Q 0 f.val
  rw [h.supported _ _ hs] at he
  have ha : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  simp only [shiftedValues,zero_add,ha,map_zero,AddChar.map_zero_eq_one,one_mul] at he
  exact he

namespace Transfers.Operators.ProperTraces
variable {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    (T : R.ProperTraces.{u,v,w,i,g,r,o,a} p H)
include T

theorem unit (f : (B.group x).IdentityTest) :
    (∑ j : (B.packet p.residual).Occ,
      let c := (B.packet p.residual).toSupport j
      Character.distribution (B.group x).haar (R.ind p c) (R.adm p c) f.val) =
        (↑(B.C.kind (B.P x).group).index : ℂ) * H 0 f.val := by
  obtain ⟨w,hw⟩ := p.word_surjective 1
  have he := kernel.{u,v,w,i,g,r,o,a} T w (by rw [hw,map_one]) f.val f.property
  have eq (c : p.Class) : (R.selfMap p w c).toLinearMap = 1 := by
    rw [R.selfMap_eq_pairedOp, hw]
    exact pairedOp_one (T.laws.unit c) (T.laws.extension c)
  have nz : (↑(B.C.kind (B.P x).group).index : ℂ) ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  unfold value at he
  simp_rw [eq,BaseChange.twistedDistribution_one] at he
  rw [← he,mul_inv_cancel_left₀ nz]

open private of_occurrences covers index_one_or_two from Langlands.Endoscopy.Classification.WordExpansion

theorem finite_and_unitary (h : B.UnitCharacters.{u,v,w,i,g,r,o} x H label) :
    (∀ c : p.Class, IsFiniteLength (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule) ∧
    ((∀ c : p.Class, IsUnitarizable (R.ind p c)) → ∀ j, (B.group x).Unitary (label j)) := by
  have hp : 0 < x.G.degree := lt_of_le_of_lt (Nat.zero_le _) (p.proper T.positive).smaller
  exact of_occurrences (B.group x) (B.packet p.residual).toSupport (covers p)
    (V := R.Space p) (R.ind p) (R.adm p) label (index_one_or_two B hp)
    (fun f => (unit.{u,v,w,i,g,r,o,a} T f).trans (h f))

theorem generated (h : B.UnitCharacters.{u,v,w,i,g,r,o} x H label) (c : p.Class) :
    Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule := by
  have len := (finite_and_unitary.{u,v,w,i,g,r,o,a} T h).1 c
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp len).1
  infer_instance

variable (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c))
include hu

theorem of_unit (h : B.UnitCharacters.{u,v,w,i,g,r,o} x H label) :
    R.LiftedTraces.{u,v,w,i,g,r,o,a} p (B.shiftedValues x H) :=
  of_finite.{u,v,w,i,g,r,o,a} T (generated.{u,v,w,i,g,r,o,a} T h) hu

/-- The finite generation condition can be tested on any one positive
presentation with these traces and unitarizable inductions. -/
theorem exists_iff : (∃ Q, B.PacketValues x (B.shiftedValues x H) Q) ↔
    ∀ c : p.Class, Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule := by
  constructor
  · rintro ⟨Q,h⟩
    exact generated.{u,v,w,i,g,r,o,a} T (PacketValues.unitCharacters.{u,v,w,i,g,r,o} h)
  intro gen
  exact LiftedTraces.exists_packet.{u,v,w,i,g,r,o,a} (of_finite.{u,v,w,i,g,r,o,a} T gen hu)

theorem packet_unitary (h : B.PacketValues x (B.shiftedValues x H) Q) :
    ∀ j, (B.group x).Unitary (Q.label j) :=
  (finite_and_unitary.{u,v,w,i,g,r,o,a} T (PacketValues.unitCharacters.{u,v,w,i,g,r,o} h)).2 hu

theorem compare (h : B.PacketValues x (B.shiftedValues x H) Q) :
    (∃ (M : R.ActionAt p) (d : M.Marking), R.Models p M ∧ d.Restricts ∧
      d.packet.Matches Q (Equiv.refl _) (AddEquiv.refl _)) ∧
    ∀ (w : p.Word) f, B.S.distribution (B.P x) Q (p.component w + (B.P x).sArthur) f =
      R.value p w f := by
  have L := of_unit.{u,v,w,i,g,r,o,a} T hu (PacketValues.unitCharacters.{u,v,w,i,g,r,o} h)
  exact ⟨LiftedTraces.identify.{u,v,w,i,g,r,o,a} L h,LiftedTraces.all_words.{u,v,w,i,g,r,o,a} L h⟩

end Transfers.Operators.ProperTraces
end Langlands.Endoscopy.Classification.PacketTable
