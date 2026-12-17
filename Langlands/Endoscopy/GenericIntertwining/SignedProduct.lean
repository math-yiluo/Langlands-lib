import Langlands.Endoscopy.GenericIntertwining.InversionProduct

/-! # Cancellation of the two classical inversion products -/

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct

/-- A signed permutation of the general linear blocks. A true sign at `i`
means that the positive index `i` has negative image. -/
structure SignedPermutation (m : ℕ) where
  perm : Equiv.Perm (Fin m)
  neg : Fin m → Bool

namespace SignedPermutation

variable {m : ℕ} {M : Type*} [CommGroup M]

abbrev Index (m : ℕ) := Fin m × Bool

/-- The sign convention makes the action commute with negation. -/
def act (w : SignedPermutation m) (x : Index m) : Index m :=
  (w.perm x.1, w.neg x.1 ^^ x.2)

/-- For `i < j`, the inversion test for the pair `(+i, ±j)` with the
sign of `j` given by `b`. -/
def inverted (w : SignedPermutation m) (i j : Fin m) (b : Bool) : Bool :=
  if w.perm j < w.perm i then !(w.neg j ^^ b) else w.neg i

/-- The three sign and order cases in the definition of the first inversion set. -/
theorem inverted_iff (w : SignedPermutation m) {i j : Fin m} (hij : i < j) (b : Bool) :
    w.inverted i j b = true ↔
      (w.act (i, false)).2 = false ∧ (w.act (j, b)).2 = false ∧ w.perm j < w.perm i ∨
      (w.act (i, false)).2 = true ∧ (w.act (j, b)).2 = false ∨
      (w.act (i, false)).2 = true ∧ (w.act (j, b)).2 = true ∧ w.perm i < w.perm j := by
  rcases lt_or_gt_of_ne (w.perm.injective.ne hij.ne) with h | h <;>
    simp only [inverted, act, h, h.not_gt] <;> cases w.neg i <;> cases w.neg j <;> cases b <;> decide

/-- Product over the inverted signed pairs, grouped by absolute indices. -/
def pairProduct (w : SignedPermutation m) (W : Index m → Index m → M) : M :=
  ∏ p ∈ pairs m, ∏ b : Bool, if w.inverted p.1 p.2 b then
    W (p.2, b) (p.1, false) / W (p.1, false) (p.2, b) else 1

/-- Product of the maximal classical ratios for blocks sent to negative indices. -/
def singleProduct (w : SignedPermutation m) (D : Index m → M) : M :=
  ∏ i : Fin m, if w.neg i then D (i, true) / D (i, false) else 1

/-- Combine the two positive roots with the same absolute indices. -/
def weight (W : Index m → Index m → M) (p : Fin m × Fin m) : M :=
  W (p.1, false) (p.2, false) * W (p.1, false) (p.2, true)

variable {w : SignedPermutation m} {W V : Index m → Index m → M}

private theorem weight_transport
    (ht : ∀ x y : Index m, x.1 ≠ y.1 → V (w.act x) (w.act y) = W x y)
    (i j : Fin m) (h : i ≠ j) :
    weight V (w.perm i, w.perm j) =
      W (i, w.neg i) (j, false) * W (i, w.neg i) (j, true) := by
  unfold weight
  rw [← ht _ _ h, ← ht _ _ h]
  cases hi : w.neg i <;> cases hj : w.neg j <;> simp [act, hi, hj, mul_comm]

/-- Quotient for a fixed pair of absolute indices. -/
theorem pair_ratio
    (ht : ∀ x y : Index m, x.1 ≠ y.1 → V (w.act x) (w.act y) = W x y)
    (hd : ∀ i j, i ≠ j → ∀ a b : Bool, W (i, !a) (j, !b) = W (j, b) (i, a))
    {i j : Fin m} (h : i < j) :
    (∏ b : Bool, if w.inverted i j b then W (j, b) (i, false) / W (i, false) (j, b) else 1) =
      weight V (reorder w.perm (i, j)) / weight W (i, j) := by
  have h₁ : W (i, true) (j, false) = W (j, true) (i, false) := hd i j h.ne false true
  have h₂ : W (i, true) (j, true) = W (j, false) (i, false) := hd i j h.ne false false
  have h₃ : W (j, false) (i, true) = W (i, false) (j, true) := hd j i h.ne.symm true false
  have h₄ : W (j, true) (i, true) = W (i, false) (j, false) := hd j i h.ne.symm false false
  rw [Fintype.prod_bool]
  by_cases hl : w.perm j < w.perm i
  · simp only [reorder, inverted, hl, ite_true, weight_transport ht j i h.ne.symm]
    cases w.neg j <;> simp [weight, h₃, h₄]
    rw [mul_comm (W (i, false) (j, false))]
    simp
  · simp only [reorder, inverted, hl, ite_false, weight_transport ht i j h.ne]
    cases w.neg i <;> simp [weight, h₁, h₂]
    rw [div_mul_div_comm, mul_comm (W (i, false) (j, false))]

/-- Quotient of all positive weights before and after transport. -/
theorem pairProduct_eq
    (ht : ∀ x y : Index m, x.1 ≠ y.1 → V (w.act x) (w.act y) = W x y)
    (hd : ∀ i j, i ≠ j → ∀ a b : Bool, W (i, !a) (j, !b) = W (j, b) (i, a)) :
    w.pairProduct W = (∏ p ∈ pairs m, weight V p) / (∏ p ∈ pairs m, weight W p) := by
  rw [← prod_reorder w.perm (weight V), ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p hp => pair_ratio ht hd (mem_pairs.mp hp)

theorem singleProduct_eq {D E : Index m → M} (ht : ∀ x, E (w.act x) = D x) :
    w.singleProduct D = (∏ i, E (i, false)) / (∏ i, D (i, false)) := by
  rw [← Equiv.prod_comp w.perm (fun i => E (i, false)), ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := ht (i, w.neg i)
  simp [act] at h
  rw [h]
  cases w.neg i <;> simp

/-- Both inversion products cancel when the weights are preserved. -/
theorem stable {D : Index m → M}
    (ht : ∀ x y : Index m, x.1 ≠ y.1 → W (w.act x) (w.act y) = W x y)
    (hd : ∀ i j, i ≠ j → ∀ a b : Bool, W (i, !a) (j, !b) = W (j, b) (i, a))
    (hs : ∀ x, D (w.act x) = D x) :
    w.pairProduct W = 1 ∧ w.singleProduct D = 1 := by
  rw [pairProduct_eq ht hd, singleProduct_eq hs]
  exact ⟨div_eq_one.mpr rfl, div_eq_one.mpr rfl⟩

end SignedPermutation

end Langlands.Endoscopy.GenericIntertwining
