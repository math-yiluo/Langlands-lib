import Langlands.Representation.RealReductive.ZuckermanTotalCochains

/-! # Counting all subsets of paired weights -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman.CochainFamily

open scoped Classical

variable {I A : Type*} [AddCommGroup A] (α : I → A) (d : A → ℤ)

/-- The two copies carry opposite weights. -/
def oppositeWeights : I ⊕ I → A := Sum.elim α (-α)

/-- The Euler sum, normalized by the parity of the number of pairs. -/
def pairedEuler : List I → A → ℤ
  | [], χ => d χ
  | i :: l, χ => pairedEuler l (χ + α i) + pairedEuler l (χ - α i) - 2 * pairedEuler l χ

private def subsetSum {J : Type*} (β : J → A) (c : ℤ) (u : Finset J) (χ : A) :=
  ∑ t ∈ u.powerset, c ^ t.card * d (χ + ∑ j ∈ t, β j)

private theorem subsetSum_insert {J : Type*} [DecidableEq J] (β : J → A) (c : ℤ) {u : Finset J} {j : J}
    (hj : j ∉ u) (χ : A) :
    subsetSum d β c (insert j u) χ = subsetSum d β c u χ + c * subsetSum d β c u (χ + β j) := by
  unfold subsetSum
  rw [Finset.sum_powerset_insert hj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have h : j ∉ t := fun h => hj (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, ← add_assoc, pow_succ]
  ring

private def both (l : List I) : Finset (I ⊕ I) :=
  (l.flatMap fun i => [Sum.inl i, Sum.inr i]).toFinset

private theorem both_mem (l : List I) (i : I) :
    (Sum.inl i ∈ both l ↔ i ∈ l) ∧ (Sum.inr i ∈ both l ↔ i ∈ l) := by simp [both]

private theorem subsetSum_pair (c : ℤ) (i : I) (l : List I) (hi : i ∉ l) (χ : A) :
    subsetSum d (oppositeWeights α) c (both (i :: l)) χ =
      subsetSum d (oppositeWeights α) c (both l) χ +
      c * subsetSum d (oppositeWeights α) c (both l) (χ - α i) +
      c * (subsetSum d (oppositeWeights α) c (both l) (χ + α i) +
        c * subsetSum d (oppositeWeights α) c (both l) χ) := by
  have hy : Sum.inr i ∉ both l := mt (both_mem l i).2.mp hi
  have hx : Sum.inl i ∉ insert (Sum.inr i) (both l) := by simp [(both_mem l i).1, hi]
  have h : both (i :: l) = insert (Sum.inl i) (insert (Sum.inr i) (both l)) := by simp [both]
  rw [h, subsetSum_insert d _ c hx, subsetSum_insert d _ c hy, subsetSum_insert d _ c hy]
  simp [oppositeWeights, sub_eq_add_neg]

private theorem both_univ [Fintype I] (l : List I) (h : ∀ i, i ∈ l) : both l = Finset.univ := by
  ext i
  cases i with
  | inl i => simp [(both_mem l i).1, h]
  | inr i => simp [(both_mem l i).2, h]

theorem pairedSum_eq_subsets [Fintype I] (l : List I) (hl : l.Nodup) (h : ∀ i, i ∈ l) (χ : A) :
    pairedSum α d l χ = ∑ t : Finset (I ⊕ I), d (χ + ∑ j ∈ t, oppositeWeights α j) := by
  have he (r : List I) (hr : r.Nodup) (a : A) :
      pairedSum α d r a = subsetSum d (oppositeWeights α) 1 (both r) a := by
    induction r generalizing a with
    | nil => simp [pairedSum, subsetSum, both]
    | cons i r ih =>
      obtain ⟨hi, hr⟩ := List.nodup_cons.mp hr
      rw [pairedSum, subsetSum_pair α d 1 i r hi, ih hr, ih hr, ih hr]
      ring
  rw [he l hl, both_univ l h]
  simp [subsetSum]

theorem pairedEuler_eq_subsets [Fintype I] (l : List I) (hl : l.Nodup) (h : ∀ i, i ∈ l) (χ : A) :
    pairedEuler α d l χ = (-1 : ℤ)^l.length *
      ∑ t : Finset (I ⊕ I), (-1 : ℤ)^t.card * d (χ + ∑ j ∈ t, oppositeWeights α j) := by
  have he (r : List I) (hr : r.Nodup) (a : A) : pairedEuler α d r a =
      (-1 : ℤ)^r.length * subsetSum d (oppositeWeights α) (-1) (both r) a := by
    induction r generalizing a with
    | nil => simp [pairedEuler, subsetSum, both]
    | cons i r ih =>
      obtain ⟨hi, hr⟩ := List.nodup_cons.mp hr
      rw [pairedEuler, subsetSum_pair α d (-1) i r hi, ih hr, ih hr, ih hr, List.length_cons,
        pow_succ]
      ring
  rw [he l hl, both_univ l h]
  simp [subsetSum]

theorem pairedSum_zero [Fintype I] (l : List I) (hl : l.Nodup) (h : ∀ i, i ∈ l) :
    pairedSum α d l 0 = ∑ t : Finset (I ⊕ I), d (∑ j ∈ t, oppositeWeights α j) := by
  simpa only [zero_add] using pairedSum_eq_subsets α d l hl h 0

theorem pairedEuler_zero [Fintype I] (l : List I) (hl : l.Nodup) (h : ∀ i, i ∈ l) :
    pairedEuler α d l 0 = (-1 : ℤ)^l.length *
      ∑ t : Finset (I ⊕ I), (-1 : ℤ)^t.card * d (∑ j ∈ t, oppositeWeights α j) := by
  simpa only [zero_add] using pairedEuler_eq_subsets α d l hl h 0

end Langlands.RealReductive.Zuckerman.CochainFamily

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module CochainFamily

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem unsigned_by_card {J : Type*} [LinearOrder J] [Fintype J] (f : Finset J → ℤ)
    (m : ℕ) (hm : Fintype.card J ≤ m) :
    (∑ i ∈ Finset.range (m+1), ∑ t : Set.powersetCard J i, f t.val) = ∑ t : Finset J, f t := by
  have h (u : Finset J) (_ : u ∈ Finset.univ) : u.card ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (u.card_le_univ.trans hm))
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_subtype (p := fun u : Finset J => u.card = i) _ (by simp)]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [Fintype I] (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L)
  (b : Basis (I ⊕ I) ℂ (L ⧸ s.toSubmodule)) (α : I → s →ₗ[ℂ] ℂ)
  (ha : ∀ i (H : s), quotientAd s H (b i) = oppositeWeights α i H • b i)
  (hfin : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))
  (l : List I) (hl : l.Nodup) (h : ∀ i, i ∈ l) (m : ℕ) (hm : Fintype.card (I ⊕ I) ≤ m)

include ha hfin hl h hm in
/-- The unsigned recursion counts the full cochain dimension when the quotient
has a basis with the indicated opposite weights. -/
theorem total_rank_paired :
    (finrank ℂ (TotalCochains π s m) : ℤ) = pairedSum α (fun χ => finrank ℂ (lieHomWeightSpace π χ)) l 0 := by
  let : LinearOrder (I ⊕ I) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hc (i : ℕ) := cochain_weight_formula π s i b (oppositeWeights α) ha hfin
  let (i : Fin (m+1)) : FiniteDimensional ℂ (relativeCochains π s i.val) := (hc _).1
  unfold TotalCochains
  rw [finrank_pi_fintype, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun i => (finrank ℂ (relativeCochains π s i) : ℤ)),
    pairedSum_zero _ _ l hl h, ← unsigned_by_card _ m hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [(hc i).2, Nat.cast_sum]

include ha hfin hl h hm in
/-- Under concentration in degree equal to the number of pairs, the normalized
Euler recursion counts the full cohomology dimension. -/
theorem cohomology_rank_paired (ht : Subsingleton (relativeCochains π s (m+1)))
    (hv : ∀ i, i ≠ l.length → Subsingleton (relativeLieAlgebraCohomology π s i)) :
    (∑ i ∈ Finset.range (m+1), (finrank ℂ (relativeLieAlgebraCohomology π s i) : ℤ)) =
      pairedEuler α (fun χ => finrank ℂ (lieHomWeightSpace π χ)) l 0 := by
  let : LinearOrder (I ⊕ I) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hc (i : ℕ) := cochain_weight_formula π s i b (oppositeWeights α) ha hfin
  rw [pairedEuler_zero _ _ l hl h, ← sum_by_card _ m hm]
  have he := relativeEuler π s (fun i => (hc i).1) m ht
  simp only [fun i => (hc i).2, Nat.cast_sum] at he
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = l.length
  · subst i
    rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  let := hv i hi
  simp [finrank_zero_of_subsingleton]

end Langlands.RealReductive.Zuckerman
