import Langlands.Endoscopy.Packet.WeightString
import Langlands.Endoscopy.Packet.CoTempered

/-! # The sign on the generators of the occurrence module -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical
open Multiset
variable {α ι : Type*} [Fintype ι] {D : α → α} {a : ι → ℕ}
    (S : ∀ i, WeightString D (a i))

/-- Number of strings whose middle position contributes the indicated class. -/
def middleMultiplicity (ρ : α) : ℕ := (∑ i, (S i).middle).count ρ

theorem middleMultiplicity_eq (ρ : ι → α)
    (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i})
    (hpar : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j)))
    (i : ι) (hi : ¬Even (a i)) :
    middleMultiplicity S (ρ i) = (Finset.univ.filter fun j => ρ j = ρ i).card := by
  rw [middleMultiplicity, count_sum', ← Nat.cast_id (Finset.card _), Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : Even (a j)
  · have hn : ρ j ≠ ρ i := fun e => hi ((hpar j i e).mp hj)
    simp [WeightString.middle, hj, hn]
  · rw [hm j hj, count_singleton, eq_comm (a := ρ i)]

theorem count_classes_mod_two (hD : Function.Involutive D) (ρ : α) (hρ : D ρ = ρ) :
    (((∑ i, (S i).classes).count ρ : ℕ) : ZMod 2) = middleMultiplicity S ρ := by
  simp only [middleMultiplicity, count_sum', Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((S i).lower.map D).count ρ = (S i).lower.count ρ := by
    simpa only [hρ] using count_map_eq_count' D (S i).lower hD.injective ρ
  rw [WeightString.classes_eq, count_add, count_add, he, Nat.cast_add, Nat.cast_add,
    CharTwo.add_self_eq_zero, zero_add]

private theorem singleton_sign (T : Multiset α) (ρ : α) (hρ : D ρ = ρ) (ht : ρ ∈ T) :
    parityCharacter (overlapWeight D T {ρ}) = -parityCharacter (T.count ρ) := by
  have he : overlapWeight D T {ρ} = if T.count ρ % 2 = 0 then (1 : ZMod 2) else 0 := by
    simp [overlapWeight, count_singleton, evenFixed, ht, hρ]
  rw [he]
  by_cases h : T.count ρ % 2 = 0
  · have hz := ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr h)
    simp [parityCharacter, h, hz]
  · have ho : (T.count ρ : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
    simp [parityCharacter, h, ho]

theorem overlapParity_odd_sign (hD : Function.Involutive D) (i : ι)
    (ρ : α) (hρ : D ρ = ρ) (hm : (S i).middle = {ρ}) :
    parityCharacter (overlapParity D (fun j => (S j).classes) (e i)) =
      -(-1 : ℂ) ^ middleMultiplicity S ρ := by
  have ht : ρ ∈ ∑ j, (S j).classes := by
    rw [Multiset.mem_sum]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [WeightString.classes_eq, hm]
    simp
  rw [overlapParity_e, WeightString.overlapWeight_classes _ _ hD, hm, singleton_sign _ _ hρ ht,
    count_classes_mod_two S hD ρ hρ, parityCharacter_natCast]

namespace GoodFamily
variable (F : GoodFamily ι) (h : ∀ i j, F.iso.r i j → (S i).classes = (S j).classes)

theorem overlapCharacter_generator (hD : Function.Involutive D)
    (ρ : ι → α) (hρ : ∀ i, D (ρ i) = ρ i)
    (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i})
    (hpar : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j))) (i : ι) :
    F.overlapCharacter D (fun j => (S j).classes) h (F.centralRelations.mkQ (e i)) =
      if Even (a i) then 1 else -(-1 : ℂ) ^ (Finset.univ.filter fun j => ρ j = ρ i).card := by
  change parityCharacter (overlapParity D (fun j => (S j).classes) (e i)) = _
  split_ifs with hi
  · rw [overlapParity_e, WeightString.overlapWeight_even _ _ hD hi, AddChar.map_zero_eq_one]
  · rw [overlapParity_odd_sign S hD i (ρ i) (hρ i) (hm i hi),
      middleMultiplicity_eq S ρ hm hpar i hi]

theorem coTemperedPacket_arthurElement (hD : Function.Involutive D) {Irr Irr' : Type*}
    (P : PairedPacket Irr F.Full) (dual : Irr → Irr') (i : P.Occ) :
    (F.coTemperedPacket D (fun j => (S j).classes) h P dual).pairing i
        (F.centralRelations.mkQ (arthurElement a)) =
      P.pairing i (F.centralRelations.mkQ (arthurElement a)) := by
  change parityCharacter (overlapParity D (fun j => (S j).classes) (arthurElement a)) * _ = _
  rw [overlapParity_arthurElement S hD, AddChar.map_zero_eq_one, one_mul]
  rfl

end GoodFamily
end Langlands.Endoscopy.Packet
