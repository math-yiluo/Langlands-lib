import Langlands.Endoscopy.Real.WhittakerSignStatement
import Mathlib.Order.Setoid.Basic

/-! # Counting orbits for the Whittaker sign -/

namespace Langlands.Endoscopy.Real

open Equiv Multiplicative

universe u v

/-- Label each singleton by its point and each longer orbit by its cycle factor. -/
private theorem rootOrbitCount_eq {X : Type v} [Fintype X] [DecidableEq X] (s : Perm X) :
    rootOrbitCount s = Fintype.card X - s.cycleType.sum + s.cycleType.card := by
  let label : X → Function.fixedPoints s ⊕ ↥s.cycleFactorsFinset := fun x =>
    if h : s x = x then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨s.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr h)⟩
  have hker : Perm.SameCycle.setoid s = Setoid.ker label := by
    apply Setoid.ext
    intro x y
    change s.SameCycle x y ↔ label x = label y
    by_cases hx : s x = x
    · constructor
      · intro h
        rw [h.eq_of_left hx]
      · intro h
        by_cases hy : s y = y
        · simp [label, hx, hy] at h
          exact (congrArg Subtype.val h).sameCycle s
        · simp [label, hx, hy] at h
    · by_cases hy : s y = y
      · simp [label, hx, hy, show ¬s.SameCycle x y from fun h => hx (h.apply_eq_self_iff.mpr hy)]
      · simpa [label, hx, hy] using Perm.sameCycle_iff_cycleOf_eq_of_mem_support
          (Perm.mem_support.mpr hx) (Perm.mem_support.mpr hy)
  have hsurj : Function.Surjective label := by
    rintro (⟨x, hx⟩ | ⟨c, hc⟩)
    · change s x = x at hx
      exact ⟨x, by simp [label, hx]⟩
    · obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have hmove := Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le hc hx)
      exact ⟨x, by simp [label, hmove, ← Perm.cycle_is_cycleOf hx hc]⟩
  rw [rootOrbitCount, hker, Nat.card_congr (Setoid.quotientKerEquivOfSurjective label hsurj),
    Nat.card_eq_fintype_card, Fintype.card_sum, Perm.card_fixedPoints, Fintype.card_coe]
  simp [Perm.cycleType_def]

private theorem sign_eq_orbit_drop {A : Type u} [Group A] {X : Type v} [Fintype X] [DecidableEq X]
    (σ : A →* Perm X) (a : A) :
    (whittakerSign σ a : ℂ) = (-1 : ℂ) ^ (Fintype.card X - rootOrbitCount (σ a)) := by
  have hle : rootOrbitCount (σ a) ≤ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _
      (Quotient.mk_surjective (s := Perm.SameCycle.setoid (σ a)))
  have hcount := rootOrbitCount_eq (σ a)
  have hsum := (σ a).sum_cycleType_le
  change ((↑(Perm.sign (σ a)) : ℤ) : ℂ) = _
  rw [Perm.sign_of_cycleType]
  push_cast
  -- The two exponents differ by twice the number of nontrivial cycles.
  apply neg_one_pow_congr
  rw [Nat.even_iff, Nat.even_iff]
  omega

private theorem mem_flip_support_iff (n : ℕ) (x : OddHeightD n) :
    x ∈ (finalCoordinateFlip n).support ↔ x.1.val.2.val + 1 = n := by
  rcases x with ⟨ij, b⟩
  rw [Perm.mem_support]
  by_cases h : ij.val.2.val + 1 = n <;> simp [finalCoordinateFlip, h]

/-- A moved root is specified by the odd distance `2*k + 1` and its sign. -/
private theorem card_flip_support (n : ℕ) :
    (finalCoordinateFlip n).support.card = n / 2 * 2 := by
  let root : Fin (n / 2) × Bool → OddHeightD n := fun p =>
    have hk := p.1.isLt
    (⟨(⟨n - (2 * p.1.val + 2), by omega⟩, ⟨n - 1, by omega⟩), by
      simp only [Fin.lt_def]
      omega⟩, p.2)
  calc
    (finalCoordinateFlip n).support.card = (Finset.univ : Finset (Fin (n / 2) × Bool)).card := by
      symm
      refine Finset.card_bij (fun p _ => root p) ?_ ?_ ?_
      · intro p _
        have hk := p.1.isLt
        rw [mem_flip_support_iff]
        simp only [root]
        omega
      · rintro ⟨k, b⟩ _ ⟨l, c⟩ _ h
        have hi := congrArg (fun x : OddHeightD n => x.1.val.1.val) h
        change n - (2 * k.val + 2) = n - (2 * l.val + 2) at hi
        have hb := congrArg (fun x : OddHeightD n => x.2) h
        exact Prod.ext (Fin.ext (by change k.val = l.val; omega)) hb
      · rintro ⟨⟨⟨i, j⟩, hij, hodd⟩, b⟩ hx
        rw [mem_flip_support_iff] at hx
        change j.val + 1 = n at hx
        change i.val < j.val at hij
        change (j.val - i.val) % 2 = 1 at hodd
        refine ⟨(⟨(j.val - i.val) / 2, by omega⟩, b), Finset.mem_univ _, ?_⟩
        refine Prod.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) rfl <;>
          simp only [root] <;> omega
    _ = n / 2 * 2 := by simp [Fintype.card_prod]

private theorem flip_orbit_drop (n : ℕ) :
    Fintype.card (OddHeightD n) - rootOrbitCount (finalCoordinateFlip n) = n / 2 := by
  have hsq : finalCoordinateFlip n ^ 2 = 1 := by
    rw [pow_two]
    ext x : 1
    exact (finalCoordinateFlip n).left_inv x
  have hsum := (finalCoordinateFlip n).sum_cycleType
  rw [Perm.cycleType_of_pow_prime_eq_one hsq, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id,
    card_flip_support] at hsum
  have hle := (finalCoordinateFlip n).sum_cycleType_le
  rw [rootOrbitCount_eq, Perm.sum_cycleType, card_flip_support]
  rw [Perm.sum_cycleType, card_flip_support] at hle
  omega

/-- The permutation sign as an orbit count and its type D specialization. -/
theorem whittakerSignFormula : WhittakerSignStatement.{u, v} := by
  refine ⟨fun σ a => sign_eq_orbit_drop σ a, ?_⟩
  intro n
  refine ⟨flip_orbit_drop n, ?_⟩
  rw [sign_eq_orbit_drop, show evenRootAction n (ofAdd 1) = finalCoordinateFlip n from rfl,
    flip_orbit_drop]

end Langlands.Endoscopy.Real
