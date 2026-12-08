import Langlands.Shimura.Unitary.Signature
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Non-vanishing of the signature form on a regular elliptic diagonal matrix -/

noncomputable section

open Matrix
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura

/-- If unit complex numbers `e i`, all different from `e k` for `i ≠ k`, satisfy
`∑_{i ≠ k} |u i|² e i = |u k|² e k` while `∑_{i ≠ k} |u i|² ≤ |u k|²`, then `u = 0`. -/
theorem eq_zero_of_normSq_sum_eq_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ℂ}
    (he : ∀ i, ‖e i‖ = 1) {k : ι} (hk : ∀ i, i ≠ k → e i ≠ e k) {u : ι → ℂ}
    (hle : ∑ i ∈ Finset.univ.erase k, Complex.normSq (u i) ≤ Complex.normSq (u k))
    (hsum : ∑ i ∈ Finset.univ.erase k, (Complex.normSq (u i) : ℂ) * e i =
      (Complex.normSq (u k) : ℂ) * e k) : u = 0 := by
  have hnorm (i : ι) : ‖e i * conj (e k)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, he, he, one_mul]
  have hek : e k * conj (e k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he k]
    simp
  have hre : ∑ i ∈ Finset.univ.erase k, Complex.normSq (u i) * (e i * conj (e k)).re =
      Complex.normSq (u k) := by
    have h := congrArg (fun z => (z * conj (e k)).re) hsum
    simp only [Finset.sum_mul, mul_assoc, hek, mul_one, Complex.re_sum,
      Complex.re_ofReal_mul, Complex.ofReal_re] at h
    exact h
  have hle1 (i : ι) : (e i * conj (e k)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (hnorm i).le
  have hnn : ∀ i ∈ Finset.univ.erase k,
      0 ≤ Complex.normSq (u i) * (1 - (e i * conj (e k)).re) :=
    fun i _ => mul_nonneg (Complex.normSq_nonneg _) (sub_nonneg.mpr (hle1 i))
  have hterm : ∀ i ∈ Finset.univ.erase k,
      Complex.normSq (u i) * (1 - (e i * conj (e k)).re) = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    apply le_antisymm _ (Finset.sum_nonneg hnn)
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hre]
    linarith
  have hzero : ∀ i, i ≠ k → u i = 0 := by
    intro i hi
    rcases mul_eq_zero.mp (hterm i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) with h | h
    · exact Complex.normSq_eq_zero.mp h
    · exfalso
      apply hk i hi
      have hr : (e i * conj (e k)).re = 1 := by linarith
      have hsq : (e i * conj (e k)).re * (e i * conj (e k)).re +
          (e i * conj (e k)).im * (e i * conj (e k)).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm i, one_pow]
      have him : (e i * conj (e k)).im = 0 := by
        rw [hr] at hsq
        nlinarith
      have h1 : e i * conj (e k) = 1 := Complex.ext (by simpa using hr) (by simpa using him)
      calc e i = e i * (e k * conj (e k)) := by rw [hek, mul_one]
        _ = (e i * conj (e k)) * e k := by ring
        _ = e k := by rw [h1, one_mul]
  have hk0 : u k = 0 := by
    have h := hsum
    rw [Finset.sum_eq_zero fun i hi => by
      rw [hzero i (Finset.ne_of_mem_erase hi), map_zero, Complex.ofReal_zero, zero_mul]] at h
    have hne : e k ≠ 0 := fun h0 => by simpa [h0] using he k
    have : (Complex.normSq (u k) : ℂ) = 0 := by
      rcases mul_eq_zero.mp h.symm with h | h
      · exact h
      · exact absurd h hne
    exact Complex.normSq_eq_zero.mp (by exact_mod_cast this)
  funext i
  by_cases hi : i = k
  · subst hi
    exact hk0
  · exact hzero i hi

/-- Transport of a Hermitian pairing along a matrix. -/
theorem star_mulVec_dotProduct_mulVec {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ)
    (v w : Fin n → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (N *ᵥ w) = star v ⬝ᵥ ((Mᴴ * N) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- The signature form of `u` against `diagonal e *ᵥ u`. -/
theorem signatureMatrix_diagonal_form {n : ℕ} (p : ℕ) (e u : Fin n → ℂ) :
    star u ⬝ᵥ (signatureMatrix n p *ᵥ (diagonal e *ᵥ u)) =
      ∑ i, (if i.val < p then (1 : ℂ) else -1) * ((Complex.normSq (u i) : ℂ) * e i) := by
  simp only [signatureMatrix, dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.mul_conj, Complex.star_def]
  ring

/-- The signature form of `u` with itself. -/
theorem signatureMatrix_form {n : ℕ} (p : ℕ) (u : Fin n → ℂ) :
    star u ⬝ᵥ (signatureMatrix n p *ᵥ u) =
      ∑ i, (if i.val < p then (1 : ℂ) else -1) * (Complex.normSq (u i) : ℂ) := by
  have h := signatureMatrix_diagonal_form p (fun _ => 1) u
  simp only [mul_one] at h
  rw [← h, diagonal_one, one_mulVec]

/-- Conjugation of the signature pairing by a similitude: if `Cᴴ J C = ν J` and
`C Y = Δ C`, then `⟨C w, Δ C w⟩_J = ν ⟨w, Y w⟩_J`. -/
theorem form_conj_of_similitude {n : ℕ} {Cm Y Δ J : Matrix (Fin n) (Fin n) ℂ} {ν : ℂ}
    (hsim : Cmᴴ * J * Cm = ν • J) (hconj : Cm * Y = Δ * Cm) (w : Fin n → ℂ) :
    star (Cm *ᵥ w) ⬝ᵥ (J *ᵥ (Δ *ᵥ (Cm *ᵥ w))) = ν * (star w ⬝ᵥ (J *ᵥ (Y *ᵥ w))) := by
  rw [mulVec_mulVec, mulVec_mulVec, star_mulVec_dotProduct_mulVec,
    show Cmᴴ * (J * Δ * Cm) = (Cmᴴ * J * Cm) * Y by
      rw [mul_assoc J, ← hconj, ← mul_assoc, ← mul_assoc, mul_assoc (Cmᴴ * J)],
    hsim, smul_mul_assoc, smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_mulVec]

/-- The signature form `⟨C w, C w⟩_J` of a similitude `Cᴴ J C = ν J`. -/
theorem form_self_of_similitude {n : ℕ} {Cm J : Matrix (Fin n) (Fin n) ℂ} {ν : ℂ}
    (hsim : Cmᴴ * J * Cm = ν • J) (w : Fin n → ℂ) :
    star (Cm *ᵥ w) ⬝ᵥ (J *ᵥ (Cm *ᵥ w)) = ν * (star w ⬝ᵥ (J *ᵥ w)) := by
  have h := form_conj_of_similitude (Y := 1) (Δ := 1) hsim (by rw [mul_one, one_mul]) w
  simpa only [one_mulVec] using h

/-- For signature `(m, 1)` and distinct unit diagonal entries, the signature pairing of a
nonzero vector `u` in the closed negative cone with `diagonal e *ᵥ u` does not vanish. -/
theorem signatureMatrix_diagonal_form_ne_zero {m : ℕ} {e : Fin (m + 1) → ℂ}
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {u : Fin (m + 1) → ℂ} (hu : u ≠ 0)
    (hneg : (star u ⬝ᵥ (signatureMatrix (m + 1) m *ᵥ u)).re ≤ 0) :
    star u ⬝ᵥ (signatureMatrix (m + 1) m *ᵥ (diagonal e *ᵥ u)) ≠ 0 := by
  intro h0
  apply hu
  have hlt (i : Fin (m + 1)) : i.val < m ↔ i ≠ Fin.last m := by
    rw [Ne, Fin.ext_iff, Fin.val_last]
    have := i.isLt
    omega
  have hsplit (f : Fin (m + 1) → ℂ) :
      ∑ i, (if i.val < m then (1 : ℂ) else -1) * f i =
        ∑ i ∈ Finset.univ.erase (Fin.last m), f i - f (Fin.last m) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
    simp only [Fin.val_last, lt_irrefl, ite_false]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((hlt i).mpr (Finset.ne_of_mem_erase hi))), one_mul]]
    ring
  rw [signatureMatrix_diagonal_form, hsplit] at h0
  rw [signatureMatrix_form, hsplit] at hneg
  refine eq_zero_of_normSq_sum_eq_of_le he (k := Fin.last m)
    (fun i hi => fun h => hi (hinj h)) ?_ (sub_eq_zero.mp h0)
  have : (∑ i ∈ Finset.univ.erase (Fin.last m), (Complex.normSq (u i) : ℂ)).re -
      Complex.normSq (u (Fin.last m)) ≤ 0 := by simpa using hneg
  rw [Complex.re_sum] at this
  simp only [Complex.ofReal_re] at this
  linarith

/-- In signature `(1, 1)`, the signature pairing of any nonzero vector `u` with
`diagonal e *ᵥ u` does not vanish when `e` has two distinct unit entries. -/
theorem signatureMatrix_two_diagonal_form_ne_zero {e : Fin 2 → ℂ}
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    star u ⬝ᵥ (signatureMatrix 2 1 *ᵥ (diagonal e *ᵥ u)) ≠ 0 := by
  intro h0
  apply hu
  rw [signatureMatrix_diagonal_form, Fin.sum_univ_two] at h0
  simp only [Fin.val_zero, Fin.val_one, Nat.lt_irrefl, zero_lt_one, ite_true, ite_false,
    one_mul, neg_one_mul] at h0
  have h1 : (Complex.normSq (u 0) : ℂ) * e 0 = (Complex.normSq (u 1) : ℂ) * e 1 := by
    linear_combination h0
  have hn : Complex.normSq (u 0) = Complex.normSq (u 1) := by
    have := congrArg norm h1
    simpa [norm_mul, he, Complex.norm_real, abs_of_nonneg (Complex.normSq_nonneg _)] using this
  have h2 : (Complex.normSq (u 0) : ℂ) * (e 0 - e 1) = 0 := by
    rw [mul_sub, h1, hn]
    ring
  have hne : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
  have hz0 : Complex.normSq (u 0) = 0 := by
    exact_mod_cast (mul_eq_zero.mp h2).resolve_right hne
  have hz1 : Complex.normSq (u 1) = 0 := hn ▸ hz0
  funext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp hz0
  · exact Complex.normSq_eq_zero.mp hz1

/-- A vector of signature-`(m, 1)` square norm at most `-1` has last coordinate of norm at
least one. -/
theorem one_le_norm_last_of_form_re_le {m : ℕ} {u : Fin (m + 1) → ℂ}
    (h : (star u ⬝ᵥ (signatureMatrix (m + 1) m *ᵥ u)).re ≤ -1) :
    1 ≤ ‖u (Fin.last m)‖ := by
  rw [signatureMatrix_form, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))] at h
  simp only [Fin.val_last, lt_irrefl, ite_false, Complex.add_re, Complex.re_sum,
    Complex.re_mul_ofReal, Complex.neg_re, Complex.one_re] at h
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase (Fin.last m),
      (if i.val < m then (1 : ℂ) else -1).re * Complex.normSq (u i) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : i.val < m := by
      have h1 := Finset.ne_of_mem_erase hi
      rw [Ne, Fin.ext_iff, Fin.val_last] at h1
      have := i.isLt
      omega
    simp [hi', Complex.normSq_nonneg]
  have hsq : 1 ≤ Complex.normSq (u (Fin.last m)) := by linarith
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (u (Fin.last m))]

end Langlands.Shimura
