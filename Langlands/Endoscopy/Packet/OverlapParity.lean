import Langlands.Endoscopy.Parameter.PairOverlap
import Langlands.Endoscopy.Packet.Pairing

/-! # The pair-count sign as a linear functional on the occurrence quotient -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical
open Parameter.DualPairs
variable {α ι : Type*} [Fintype ι] (D : α → α) (T : Multiset α)

/-- The classes of positive even multiplicity in the total multiset, fixed by duality. -/
def evenFixed : Finset α := T.toFinset.filter fun a => D a = a ∧ T.count a % 2 = 0

/-- Parity of the multiplicity contributed to these classes. -/
def overlapWeight : Multiset α →+ ZMod 2 where
  toFun M := ∑ a ∈ evenFixed D T, (M.count a : ZMod 2)
  map_zero' := by simp
  map_add' M N := by simp [Multiset.count_add, Finset.sum_add_distrib]

theorem overlapWeight_total : overlapWeight D T T = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (Finset.mem_filter.mp ha).2.2)

theorem overlapWeight_add (P N : Multiset α) :
    overlapWeight D (P + N) N = ((residual D P ∩ residual D N).card : ZMod 2) := by
  have h : residual D P ∩ residual D N =
      (evenFixed D (P + N)).filter (fun a => N.count a % 2 = 1) := by
    ext a
    simp only [Finset.mem_inter, mem_residual, evenFixed, Finset.mem_filter,
      Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_add]
    by_cases ha : D a = a
    · simp only [ha, true_and]; omega
    · simp [ha]
  rw [h, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ho
  · exact ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr ho)
  · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (by omega))

variable (M : ι → Multiset α)

/-- Linear form controlling the overlap sign, in coordinates on occurrences. -/
def overlapParity : A ι →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i * overlapWeight D (∑ j, M j) (M i)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_assoc]

theorem overlapParity_e (i : ι) :
    overlapParity D M (e i) = overlapWeight D (∑ j, M j) (M i) := by
  simp [overlapParity, e]

theorem overlapParity_z : overlapParity D M (z ι) = 0 := by
  simpa [overlapParity, z, ← map_sum] using overlapWeight_total D (∑ i, M i)

theorem overlapParity_split {κ ν : Type*} [Fintype κ] [Fintype ν]
    (b : κ ⊕ ν ≃ ι) (x : A ι) (hp : ∀ i, x (b (.inl i)) = 0)
    (hn : ∀ j, x (b (.inr j)) = 1) :
    overlapParity D M x = ((residual D (∑ i, M (b (.inl i))) ∩
      residual D (∑ j, M (b (.inr j)))).card : ZMod 2) := by
  change (∑ i, x i * overlapWeight D (∑ j, M j) (M i)) = _
  rw [← Equiv.sum_comp b (fun i => x i * overlapWeight D (∑ j, M j) (M i)), Fintype.sum_sum_type]
  simp only [hp, hn, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
  rw [← map_sum, ← Equiv.sum_comp b M, Fintype.sum_sum_type]
  exact overlapWeight_add D _ _

namespace GoodFamily
variable (F : GoodFamily ι)

theorem centralRelations_le_ker_overlapParity
    (h : ∀ i j, F.iso.r i j → M i = M j) :
    F.centralRelations ≤ LinearMap.ker (overlapParity D M) := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hij,rfl⟩
    change overlapParity D M (e i + e j) = 0
    rw [map_add, overlapParity_e, overlapParity_e, h i j hij]
    exact CharTwo.add_self_eq_zero _
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = z ι)
    exact overlapParity_z D M

/-- The descended parity functional on the full component presentation. -/
def fullOverlapParity (h : ∀ i j, F.iso.r i j → M i = M j) : F.Full →ₗ[ZMod 2] ZMod 2 :=
  F.centralRelations.liftQ (overlapParity D M) (F.centralRelations_le_ker_overlapParity D M h)

theorem fullOverlapParity_mkQ (h : ∀ i j, F.iso.r i j → M i = M j) (x : A ι) :
    F.fullOverlapParity D M h (F.centralRelations.mkQ x) = overlapParity D M x := rfl

end GoodFamily
end Langlands.Endoscopy.Packet
