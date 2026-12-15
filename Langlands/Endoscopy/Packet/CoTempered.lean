import Langlands.Endoscopy.Packet.OverlapParity

/-! # The co-tempered packet construction on labeled occurrences -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical
open Parameter.DualPairs
universe u v w t

/-- The nontrivial complex character of the group of order two. -/
def parityCharacter : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero]

theorem parityCharacter_natCast (n : ℕ) : parityCharacter n = (-1 : ℂ) ^ n := by
  have h : parityCharacter 1 = -1 := by simp [parityCharacter]
  simpa only [nsmul_eq_mul, mul_one, h] using parityCharacter.map_nsmul_eq_pow n 1

namespace GoodFamily
variable {ι : Type v} [Fintype ι] (F : GoodFamily ι) {α : Type*}
    (D : α → α) (M : ι → Multiset α) (h : ∀ i j, F.iso.r i j → M i = M j)

/-- The correction character on the full component quotient. -/
def overlapCharacter : AddChar F.Full ℂ :=
  parityCharacter.compAddMonoidHom (F.fullOverlapParity D M h).toAddMonoidHom

theorem overlapCharacter_sq (x : F.Full) :
    F.overlapCharacter D M h x * F.overlapCharacter D M h x = 1 := by
  change parityCharacter (F.fullOverlapParity D M h x) *
    parityCharacter (F.fullOverlapParity D M h x) = 1
  rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

theorem overlapCharacter_split {κ ν : Type*} [Fintype κ] [Fintype ν]
    (b : κ ⊕ ν ≃ ι) (x : A ι) (hp : ∀ i, x (b (.inl i)) = 0)
    (hn : ∀ j, x (b (.inr j)) = 1) :
    F.overlapCharacter D M h (F.centralRelations.mkQ x) =
      (-1 : ℂ) ^ (residual D (∑ i, M (b (.inl i))) ∩ residual D (∑ j, M (b (.inr j)))).card := by
  change parityCharacter (F.fullOverlapParity D M h (F.centralRelations.mkQ x)) = _
  rw [fullOverlapParity_mkQ, overlapParity_split D M b x hp hn, parityCharacter_natCast]

variable {Irr : Type u} {Irr' : Type t} (P : PairedPacket.{u,v,w} Irr F.Full) (dual : Irr → Irr')

/-- Preserve occurrences, relabel by the supplied duality map, and multiply the pairing
by the sign of the extra pairs. The two component presentations are identified on indices. -/
def coTemperedPacket : PairedPacket.{t,v,w} Irr' F.Full where
  Occ := P.Occ
  label i := dual (P.label i)
  pairing i := F.overlapCharacter D M h * P.pairing i

theorem coTemperedPacket_label (i : P.Occ) :
    (F.coTemperedPacket D M h P dual).label i = dual (P.label i) := rfl

theorem coTemperedPacket_multiplicity (hd : Function.Injective dual) (σ : Irr) :
    (F.coTemperedPacket D M h P dual).multiplicity (dual σ) = P.multiplicity σ := by
  apply Fintype.card_congr
  exact ⟨fun i => ⟨i.val, hd i.property⟩, fun i => ⟨i.val, congrArg dual i.property⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem coTemperedPacket_twice (back : Irr' → Irr) (hd : Function.LeftInverse back dual) :
    F.coTemperedPacket D M h (F.coTemperedPacket D M h P dual) back = P := by
  have hl : (fun i => back (dual (P.label i))) = P.label := funext fun i => hd _
  have hc : (fun i => F.overlapCharacter D M h * (F.overlapCharacter D M h * P.pairing i)) =
      P.pairing := by
    funext i
    ext x
    change F.overlapCharacter D M h x * (F.overlapCharacter D M h x * P.pairing i x) = _
    rw [← mul_assoc, overlapCharacter_sq, one_mul]
  unfold coTemperedPacket
  dsimp only
  rw [hl,hc]

theorem coTemperedPacket_pairing {κ ν : Type*} [Fintype κ] [Fintype ν]
    (b : κ ⊕ ν ≃ ι) (x : A ι) (hp : ∀ i, x (b (.inl i)) = 0)
    (hn : ∀ j, x (b (.inr j)) = 1) (i : P.Occ) :
    (F.coTemperedPacket D M h P dual).pairing i (F.centralRelations.mkQ x) =
      (-1 : ℂ) ^ (residual D (∑ i, M (b (.inl i))) ∩ residual D (∑ j, M (b (.inr j)))).card *
      P.pairing i (F.centralRelations.mkQ x) := by
  rw [← F.overlapCharacter_split D M h b x hp hn]
  rfl

end GoodFamily
end Langlands.Endoscopy.Packet
