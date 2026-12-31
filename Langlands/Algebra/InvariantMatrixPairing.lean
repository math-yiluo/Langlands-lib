import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.BilinearMap

/-! # Symmetric invariant matrix pairings over a subfield -/

noncomputable section
open Matrix
namespace Langlands.CentralSimple
namespace InvariantMatrixPairing

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι] [DecidableEq ι]

private theorem diag_sum (h : Matrix ι ι E →ₗ[K] K)
    (ho : ∀ i j : ι, i ≠ j → ∀ a : E, h (single i j a) = 0) (X : Matrix ι ι E) :
    h X = ∑ i, h (single i i (X i i)) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum, Finset.sum_eq_single i (fun j _ hj => ho i j hj.symm _) (by simp)]

variable (B : Matrix ι ι E →ₗ[K] Matrix ι ι E →ₗ[K] K)
  (hs : ∀ X Y, B X Y = B Y X)
  (hi : ∀ X Y Z, B (X * Y - Y * X) Z = B X (Y * Z - Z * Y))

private def coeff (i j : ι) : E →ₗ[K] K :=
  (B (single i i 1)).comp (singleLinearMap K i i - singleLinearMap K j j)

include hi in
private theorem diag_pair (i : ι) (X : Matrix ι ι E) :
    B (single i i 1) X = ∑ k, B (single i i 1) (single k k (X k k)) := by
  apply diag_sum
  intro k l hkl a
  have hc : single i i (1 : E) * single k k 1 - single k k 1 * single i i 1 = 0 := by
    by_cases h : i = k
    · subst i; rw [sub_self]
    rw [single_mul_single_of_ne (h := h), single_mul_single_of_ne (h := Ne.symm h), sub_self]
  have h := hi (single i i 1) (single k k 1) (single k l a)
  rw [hc, map_zero, LinearMap.zero_apply, single_mul_single_same,
    single_mul_single_of_ne (h := hkl.symm), one_mul, sub_zero] at h
  exact h.symm

include hi in
private theorem off_pair {i j : ι} (hij : i ≠ j) (a : E) (Y : Matrix ι ι E) :
    B (single i j a) Y = coeff B i j (a * Y j i) := by
  have h := hi (single i i 1) (single i j a) Y
  rw [single_mul_single_same, one_mul, single_mul_single_of_ne (h := hij.symm), sub_zero,
    map_sub, diag_pair B hi, diag_pair B hi] at h
  rw [h, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [single_mul_apply_same, mul_single_apply_same, mul_comm (Y j i)]
    exact (map_sub (B (single i i 1)) (single i i _) (single j j _)).symm
  · intro k _ hk
    rw [mul_single_apply_of_ne _ _ _ _ _ hk, single_zero, map_zero]
  · simp
  · intro k _ hk
    rw [single_mul_apply_of_ne _ _ _ _ _ hk, single_zero, map_zero]
  · simp

include hi in
private theorem coeff_row {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (a : E) :
    coeff B i j a = coeff B i k a := by
  have h := hi (single i j a) (single j k 1) (single k i 1)
  rw [single_mul_single_same, mul_one, single_mul_single_of_ne (h := hik.symm), sub_zero,
    single_mul_single_same, one_mul, single_mul_single_of_ne (h := hij), sub_zero,
    off_pair B hi hik, off_pair B hi hij, single_apply_same, single_apply_same, mul_one] at h
  exact h.symm

include hi hs in
private theorem coeff_symm {i j : ι} (hij : i ≠ j) (a : E) : coeff B i j a = coeff B j i a := by
  have h := hs (single i j a) (single j i 1)
  rw [off_pair B hi hij, off_pair B hi hij.symm, single_apply_same, single_apply_same,
    mul_one, one_mul] at h
  exact h

include hi hs in
private theorem off_formula [Nontrivial ι] :
    ∃ l : E →ₗ[K] K, ∀ i j : ι, i ≠ j → ∀ (a : E) (Y : Matrix ι ι E),
      B (single i j a) Y = l (a * Y j i) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne ι
  refine ⟨coeff B p q, fun i j hij a Y => ?_⟩
  rw [off_pair B hi hij]
  by_cases h : i = p
  · subst i; exact coeff_row B hi hij hpq _
  rw [coeff_row B hi hij h, coeff_symm B hs hi h, coeff_row B hi (Ne.symm h) hpq]

include hi hs in
/-- In one trace-zero argument, an invariant symmetric pairing on the matrix algebra
is the transfer of the trace of the product. -/
theorem exists_transfer : ∃ l : E →ₗ[K] K, ∀ X Y : Matrix ι ι E, X.trace = 0 →
    B X Y = l (X * Y).trace := by
  cases subsingleton_or_nontrivial ι with
  | inl h =>
    refine ⟨0, fun X Y hX => ?_⟩
    have : X = 0 := by
      ext i j
      rw [Subsingleton.elim j i]
      rw [Matrix.trace, Finset.sum_eq_single i] at hX
      · exact hX
      · intro k _ hk
        exact (hk (Subsingleton.elim k i)).elim
      · simp
    rw [this, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | inr h =>
    obtain ⟨l, hl⟩ := off_formula B hs hi
    obtain ⟨p⟩ := (inferInstance : Nonempty ι)
    refine ⟨l, fun X Y hX => ?_⟩
    let g : Matrix ι ι E →ₗ[K] K := B.flip Y -
      l.comp ((traceLinearMap ι K E).comp (LinearMap.mulRight K Y))
    have hg (Z : Matrix ι ι E) : g Z = B Z Y - l (Z * Y).trace := rfl
    have ho (i j : ι) (hij : i ≠ j) (a : E) : g (single i j a) = 0 := by
      rw [hg, hl i j hij, trace_single_mul, smul_eq_mul, sub_self]
    have hd (i : ι) (a : E) : g (single i i a) = g (single p p a) := by
      by_cases hip : i = p
      · rw [hip]
      apply sub_eq_zero.mp
      rw [← map_sub, hg]
      have hb := hi (single i p a) (single p i 1) Y
      rw [single_mul_single_same, single_mul_single_same, mul_one, one_mul, hl i p hip,
        sub_apply, single_mul_apply_same, mul_single_apply_same, one_mul, mul_one] at hb
      rw [hb, sub_mul, trace_sub, trace_single_mul, trace_single_mul, smul_eq_mul, smul_eq_mul,
        mul_sub, sub_self]
    apply sub_eq_zero.mp
    rw [← hg, diag_sum g ho]
    let m := g.comp (singleLinearMap K p p)
    calc
      _ = ∑ i, m (X i i) := Finset.sum_congr rfl fun i _ => hd i _
      _ = m X.trace := (map_sum m (fun i => X i i) Finset.univ).symm
      _ = 0 := by rw [hX, map_zero]

end InvariantMatrixPairing
end Langlands.CentralSimple
