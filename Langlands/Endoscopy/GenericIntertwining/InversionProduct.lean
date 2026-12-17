import Langlands.Group.GL.UpperBruhatFiltration
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Cancellation of the maximal ratios for general linear groups -/

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear

namespace InversionProduct

variable {m : ℕ} {M : Type*} [CommGroup M]

/-- Positive differences of block indices, represented by increasing pairs. -/
def pairs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2

@[simp] theorem mem_pairs {p : Fin m × Fin m} : p ∈ pairs m ↔ p.1 < p.2 := by
  simp [pairs]

/-- Apply the permutation to an unordered pair and put it back in increasing order. -/
def reorder (w : Equiv.Perm (Fin m)) (p : Fin m × Fin m) : Fin m × Fin m :=
  if w p.2 < w p.1 then (w p.2, w p.1) else (w p.1, w p.2)

theorem reorder_mem (w : Equiv.Perm (Fin m)) (p : Fin m × Fin m) (hp : p ∈ pairs m) :
    reorder w p ∈ pairs m := by
  rw [mem_pairs] at hp ⊢
  unfold reorder
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹_›) (w.injective.ne hp.ne)

theorem reorder_inverse (w : Equiv.Perm (Fin m)) (p : Fin m × Fin m) (hp : p ∈ pairs m) :
    reorder w.symm (reorder w p) = p := by
  rw [mem_pairs] at hp
  unfold reorder
  by_cases h : w p.2 < w p.1 <;> simp [h, hp, hp.not_gt]

/-- A reordering permutes the full set of positive pairs. -/
theorem prod_reorder (w : Equiv.Perm (Fin m)) (W : Fin m × Fin m → M) :
    ∏ p ∈ pairs m, W (reorder w p) = ∏ p ∈ pairs m, W p :=
  Finset.prod_nbij' (reorder w) (reorder w.symm) (reorder_mem w) (reorder_mem w.symm)
    (reorder_inverse w) (reorder_inverse w.symm) (fun _ _ => rfl)

/-- The full product for the reversed dual list has the same weights when
we reverse the indices and exchange the arguments. -/
theorem prod_reverse (W : Fin m → Fin m → M) :
    ∏ p ∈ pairs m, W p.2.rev p.1.rev = ∏ p ∈ pairs m, W p.1 p.2 := by
  let f : Fin m × Fin m → Fin m × Fin m := fun p => (p.2.rev, p.1.rev)
  have hm : ∀ p ∈ pairs m, f p ∈ pairs m := by
    intro p hp
    simpa [f, Fin.rev_lt_rev] using hp
  have hi : ∀ p ∈ pairs m, f (f p) = p := by intros; simp [f]
  exact Finset.prod_nbij' f f hm hm hi hi (fun _ _ => rfl)

/-- The product of the ordered local L-values over positive pairs. -/
def total (W : Fin m → Fin m → M) : M := ∏ p ∈ pairs m, W p.1 p.2

/-- The maximal-step product for an arbitrary permutation. -/
def ratios (w : Equiv.Perm (Fin m)) (W : Fin m → Fin m → M) : M :=
  ∏ p ∈ permutationInversions m w, W p.2 p.1 / W p.1 p.2

/-- If the ordered weights are transported by `w`, the ratio product is
the quotient of the totals for the two orders. -/
theorem ratios_eq (w : Equiv.Perm (Fin m)) (W V : Fin m → Fin m → M)
    (h : ∀ i j, i ≠ j → V (w i) (w j) = W i j) :
    ratios w W = total V / total W := by
  have hi : permutationInversions m w = (pairs m).filter (fun p => w p.2 < w p.1) := by
    ext p
    simp [mem_permutationInversions_iff]
  unfold ratios total
  rw [hi, Finset.prod_filter, ← prod_reorder w (fun p => V p.1 p.2), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hn := (mem_pairs.mp hp).ne
  by_cases hlt : w p.2 < w p.1 <;> simp [reorder, hlt, h _ _ hn, h _ _ hn.symm]

/-- The ratios telescope through an intermediate list. -/
theorem ratios_mul (w t : Equiv.Perm (Fin m)) (W V : Fin m → Fin m → M)
    (h : ∀ i j, i ≠ j → V (w i) (w j) = W i j) :
    ratios (t * w) W = ratios t V * ratios w W := by
  let U := fun i j => V (t.symm i) (t.symm j)
  have ht : ∀ i j, i ≠ j → U (t i) (t j) = V i j := by intros; simp [U]
  have htw : ∀ i j, i ≠ j → U ((t * w) i) ((t * w) j) = W i j := by
    intro i j hij
    exact (ht _ _ (w.injective.ne hij)).trans (h i j hij)
  rw [ratios_eq _ W U htw, ratios_eq _ V U ht, ratios_eq _ W V h, div_mul_div_cancel]

/-- Ordinary stabilizer case. -/
theorem stable (w : Equiv.Perm (Fin m)) (W : Fin m → Fin m → M)
    (h : ∀ i j, i ≠ j → W (w i) (w j) = W i j) : ratios w W = 1 := by
  rw [ratios_eq w W W h]
  exact div_eq_one.mpr rfl

/-- Twisted case. The reversed pair reflects the two conjugate duals. -/
theorem twisted (w : Equiv.Perm (Fin m)) (W : Fin m → Fin m → M)
    (h : ∀ i j, i ≠ j → W (w j).rev (w i).rev = W i j) : ratios w W = 1 := by
  rw [ratios_eq w W (fun i j => W j.rev i.rev) h]
  exact (div_eq_one.mpr (prod_reverse W))

end InversionProduct

end Langlands.Endoscopy.GenericIntertwining
