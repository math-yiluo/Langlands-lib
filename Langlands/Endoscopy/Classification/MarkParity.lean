import Langlands.Endoscopy.Classification.ResidualDeterminant
import Langlands.Endoscopy.Classification.PacketDeterminationProof

/-! # Parity of joint multiplicities from supported tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o

namespace PacketDetermination
variable {I A : Type*} [AddCommGroup A] (P Q : PairedPacket.{_,_,o} I A)

def copies (z : I × AddChar A ℂ) : ℕ := Fintype.card {j // mark P j = z}

def join : PairedPacket.{_,_,o} I A where
  Occ := P.Occ ⊕ Q.Occ
  label := Sum.elim P.label Q.label
  pairing := Sum.elim P.pairing Q.pairing

theorem copies_join (z : I × AddChar A ℂ) :
    copies (join P Q) z = copies P z + copies Q z := by
  apply Nat.cast_injective (R := ℂ)
  simp only [copies, Fintype.card_subtype, Nat.cast_add, ← Finset.sum_boole]
  exact Fintype.sum_sum_type (fun j : P.Occ ⊕ Q.Occ =>
    if mark (join P Q) j = z then (1 : ℂ) else 0)

theorem copies_le_one (h : Function.Injective (mark P)) (z : I × AddChar A ℂ) :
    copies P z ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro j k
  exact Subtype.ext (h (j.property.trans k.property.symm))

theorem matches_of_copies (h : ∀ z, copies P z = copies Q z) :
    P.Matches Q (Equiv.refl _) (AddEquiv.refl _) := by
  let e (z : I × AddChar A ℂ) : {j // mark P j = z} ≃ {k // mark Q k = z} :=
    Fintype.equivOfCardEq (h z)
  refine ⟨Equiv.ofFiberEquiv e, fun j => ?_, fun j a => ?_⟩
  · exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e j)
  exact congrArg (fun z : I × AddChar A ℂ => z.2 a) (Equiv.ofFiberEquiv_map e j)

theorem copies_of_branching [Finite A] (h : P.Branching Q (AddMonoidHom.id A)
    (fun π => Finsupp.single π 1)) (z : I × AddChar A ℂ) : copies P z = copies Q z := by
  apply Nat.cast_injective (R := ℂ)
  unfold copies
  rw [← coefficient_mark P z, ← coefficient_mark Q z]
  exact congrArg (fun t : I →₀ ℂ => t z.1) (PairedPacket.WeightedIdentity.coefficients h z.2)

end PacketDetermination

namespace PacketTable
open PacketDetermination
open private detPacket det_value split_value from Langlands.Endoscopy.Classification.ResidualDeterminant
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)}

/-- The reference packet has support on the predicted component. Its values
there coincide with the proposed packet, whose other values are unknown. -/
structure SupportedReference (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)) : Prop where
  same : ∀ s f, B.S.OnComponent ((B.P x).family.det s) f →
    B.S.distribution (B.P x) (B.packet x) s f = B.S.distribution (B.P x) Q s f
  off : ∀ s f, B.S.OnComponent ((B.P x).family.det s + 1) f → B.S.distribution (B.P x) Q s f = 0

private theorem join_value (P Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (join P Q) s f =
      B.S.distribution (B.P x) P s f + B.S.distribution (B.P x) Q s f := by
  unfold ECR.Spectrum.distribution
  rw [← mul_add]
  exact congrArg (_ * ·) (Fintype.sum_sum_type _)

variable (t : B.S.DetTwist (B.P x).group) (hz : (B.P x).family.det (z _) = 0)

/-- The two counts of each mark before and after twisting may differ by at most one. -/
def BalancedMarks : Prop := ∀ m,
  copies (B.packet x) m ≤ copies (detPacket t hz) m + 1 ∧
    copies (detPacket t hz) m ≤ copies (B.packet x) m + 1

theorem balancedMarks_of_injective (h : Function.Injective (mark (B.packet x))) :
    BalancedMarks t hz := by
  have h' : Function.Injective (mark (detPacket t hz)) := by
    intro j k e
    apply h
    apply Prod.ext
    · exact t.twist.injective (congrArg Prod.fst e)
    · exact mul_left_cancel (congrArg Prod.snd e)
  intro m
  exact ⟨(copies_le_one _ h m).trans (Nat.le_add_left _ _),
    (copies_le_one _ h' m).trans (Nat.le_add_left _ _)⟩

namespace SupportedReference
variable (T : B.SupportedReference x Q) (split : B.S.ComponentTests (B.P x).group)
include T split

theorem doubled (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (join (B.packet x) (detPacket t hz)) s f =
      B.S.distribution (B.P x) (join Q Q) s f := by
  obtain ⟨f₁,f₂,h₁,h₂,hf⟩ := split.split ((B.P x).family.det s) f
  rw [join_value,join_value,split_value (B.packet x) s f f₁ f₂ hf,
    split_value (detPacket t hz) s f f₁ f₂ hf,split_value Q s f f₁ f₂ hf,
    det_value t hz s h₁,det_value t hz s h₂,← add_assoc ((B.P x).family.det s),
    CharTwo.add_self_eq_zero,zero_add,AddChar.map_zero_eq_one,T.off s f₂ h₂,T.same s f₁ h₁,
    show parityCharacter 1 = -1 by simp [parityCharacter]]
  ring

theorem mark_parity (m : B.S.Irr (B.P x).group × AddChar (B.P x).family.Full ℂ) :
    copies (B.packet x) m + copies (detPacket t hz) m = 2 * copies Q m := by
  rw [two_mul,← copies_join,← copies_join]
  apply copies_of_branching
  apply (B.S.branching_iff _ _ _ _ (localIndependence.2 B x)).mpr
  intro b f
  obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective b
  rw [B.S.weightedValue_single, ← B.S.distribution_shift, doubled t hz T split,
    B.S.distribution_shift]
  rfl

theorem packetMatches (h : BalancedMarks t hz) :
    (B.packet x).Matches Q (Equiv.refl _) (AddEquiv.refl _) := by
  apply matches_of_copies
  intro m
  have he := mark_parity t hz T split m
  obtain ⟨h₁,h₂⟩ := h m
  omega

theorem detSupport (h : BalancedMarks t hz) : B.DetSupport x := by
  intro _ s f hf
  rw [← distribution_of_matches (B := B) (P := B.P x) (packetMatches t hz T split h) s f]
  exact T.off s f hf

end SupportedReference
end PacketTable
end Langlands.Endoscopy.Classification
