import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Change of compact subgroup in a centralizer class number -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
universe u

/-- The group of degree-zero elements, its rational and compact subgroups,
and the multiplicity set for the kernel on coinvariants. -/
structure CentralizerQuotient (T : Type u) [CommGroup T] where
  rational : Subgroup T
  compact : Subgroup T
  classes : (rational ⊔ compact).index ≠ 0
  units : Nat.card ↥(rational ⊓ compact) ≠ 0
  kernel : Type u
  [finite : Finite kernel]
  [nonempty : Nonempty kernel]

namespace CentralizerQuotient
attribute [instance] finite nonempty
variable {T : Type u} [CommGroup T] (C : CentralizerQuotient T)

/-- The common factor when the compact subgroup has volume one. -/
def factor : ℂ := (Nat.card C.kernel : ℂ) * (C.rational ⊔ C.compact).index /
  Nat.card ↥(C.rational ⊓ C.compact)

theorem factor_ne_zero : C.factor ≠ 0 := div_ne_zero
  (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr C.classes))
    (Nat.cast_ne_zero.mpr C.units)

/-- Orbit and stabilizer factors change in opposite directions as the
compact subgroup is replaced by a subgroup. -/
theorem index_balance {L : Subgroup T} (h : L ≤ C.compact) :
    (C.rational ⊔ L).index * Nat.card ↥(C.rational ⊓ C.compact) =
      (C.rational ⊔ C.compact).index * L.relIndex C.compact * Nat.card ↥(C.rational ⊓ L) := by
  let R := C.rational
  let K := C.compact
  have hm : (R ⊔ L).relIndex (R ⊔ K) = (L ⊔ R ⊓ K).relIndex K := by
    have hs : R ⊔ K = (R ⊔ L) ⊔ K := by rw [sup_assoc, sup_eq_right.mpr h]
    rw [hs, Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right (R ⊔ L) K,
      sup_comm R L, sup_inf_assoc_of_le R h]
  have hd : L.relIndex K = L.relIndex (R ⊓ K) * (R ⊔ L).relIndex (R ⊔ K) := by
    rw [hm, ← Subgroup.relIndex_sup_left (R ⊓ K) L,
      Subgroup.relIndex_mul_relIndex L (L ⊔ R ⊓ K) K le_sup_left (sup_le h inf_le_right)]
  have hc : L.relIndex (R ⊓ K) * Nat.card ↥(R ⊓ L) = Nat.card ↥(R ⊓ K) := by
    have he := Subgroup.relIndex_mul_card L (R ⊓ K)
    rw [inf_left_comm, inf_eq_left.mpr h] at he
    exact he
  change (R ⊔ L).index * Nat.card ↥(R ⊓ K) = (R ⊔ K).index * L.relIndex K * Nat.card ↥(R ⊓ L)
  rw [← Subgroup.relIndex_mul_index (show R ⊔ L ≤ R ⊔ K from sup_le_sup_left h _), ← hc, hd]
  ring

theorem refined_finite {L : Subgroup T} (h : L ≤ C.compact) (hi : L.relIndex C.compact ≠ 0) :
    Finite (T ⧸ (C.rational ⊔ L)) ∧ Finite ↥(C.rational ⊓ L) := by
  let : Finite ↥(C.rational ⊓ C.compact) := Nat.finite_of_card_ne_zero C.units
  have hf : Finite ↥(C.rational ⊓ L) := Finite.of_injective _
    (Subgroup.inclusion_injective (show C.rational ⊓ L ≤ C.rational ⊓ C.compact from inf_le_inf_left _ h))
  refine ⟨Nat.finite_of_card_ne_zero ?_, hf⟩
  change (C.rational ⊔ L).index ≠ 0
  intro hz
  have he := C.index_balance h
  rw [hz, zero_mul] at he
  exact (mul_ne_zero (mul_ne_zero C.classes hi) Nat.card_pos.ne') he.symm

theorem refined_factor {L : Subgroup T} (h : L ≤ C.compact) (hi : L.relIndex C.compact ≠ 0) :
    (Nat.card C.kernel : ℂ) * (C.rational ⊔ L).index / Nat.card ↥(C.rational ⊓ L) =
      C.factor * L.relIndex C.compact := by
  have := (C.refined_finite h hi).2
  have he := congrArg (Nat.cast : ℕ → ℂ) (C.index_balance h)
  simp only [Nat.cast_mul] at he
  unfold factor
  rw [div_mul_eq_mul_div, div_eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr C.units), mul_assoc, he]
  ring

end CentralizerQuotient
end Langlands.Endoscopy.Weighted
