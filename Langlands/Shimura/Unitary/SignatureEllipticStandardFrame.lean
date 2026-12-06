import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Shimura.Unitary.SignatureSimilitudeFrame
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Signature-unitary eigenframes of elliptic similitudes -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Shimura

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The permutation matrix whose column `i` is the standard vector at `e i`. -/
def signaturePermutationUnit (e : Equiv.Perm (Fin n)) : Matˣ :=
  (Matrix.permMatrixHom (R := ℂ)).toHomUnits e

/-- Moving a diagonal matrix across a permutation of the columns reindexes
its diagonal by the column permutation. -/
theorem diagonal_mul_signaturePermutationUnit (e : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    diagonal d * (signaturePermutationUnit e).val =
      (signaturePermutationUnit e).val * diagonal (d ∘ e) := by
  change diagonal d * (e⁻¹).permMatrix ℂ = (e⁻¹).permMatrix ℂ * diagonal (d ∘ e)
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  change diagonal d i (e j) = diagonal (d ∘ e) (e.symm i) j
  by_cases h : i = e j
  · simp [h]
  · have h' : e.symm i ≠ j := fun h' => h (e.symm_apply_eq.mp h')
    simp [h, h']

/-- Conjugating a diagonal Gram matrix by a permutation matrix reindexes
the diagonal by the corresponding permutation. -/
theorem signaturePermutationUnit_gram (e : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    (signaturePermutationUnit e).valᴴ * diagonal d * (signaturePermutationUnit e).val =
      diagonal (d ∘ e) := by
  let P := signaturePermutationUnit e
  have hP : P.valᴴ = P⁻¹.val := by
    let f : Equiv.Perm (Fin n) →* Matˣ := (Matrix.permMatrixHom (n := Fin n) (R := ℂ)).toHomUnits
    change (f e).valᴴ = ((f e)⁻¹).val
    rw [← map_inv f]
    exact Matrix.conjTranspose_permMatrix e⁻¹
  change P.valᴴ * diagonal d * P.val = _
  rw [hP, mul_assoc, diagonal_mul_signaturePermutationUnit, ← mul_assoc, P.inv_mul, one_mul]

private theorem signedFrame_gram_entry {r : ℕ} (U : Matˣ) (b : Fin n → Bool)
    (hU : U.valᴴ * signatureMatrix n r * U.val = diagonal (fun i => if b i then 1 else -1))
    (i j : Fin n) :
    star (U.val *ᵥ Pi.single i 1) ⬝ᵥ (signatureMatrix n r *ᵥ (U.val *ᵥ Pi.single j 1)) =
      (diagonal (fun i => if b i then 1 else -1) : Mat) i j := by
  rw [← dotProduct_gram_mulVec, hU, single_dotProduct_mulVec_single]

private theorem signedFrame_definite {r : ℕ} (hr : n ≤ r) (U : Matˣ) (b : Fin n → Bool)
    (hU : U.valᴴ * signatureMatrix n r * U.val = diagonal (fun i => if b i then 1 else -1))
    (i : Fin n) : b i = true := by
  have hi : U.val *ᵥ Pi.single i (1 : ℂ) ≠ 0 := by
    intro h
    have h' := congrFun (eq_zero_of_unit_mulVec_eq_zero U h) i
    simp at h'
  have hp := re_signatureForm_pos (r := r) hi
    (fun j hj => False.elim (not_le_of_gt j.isLt (hr.trans hj)))
  rw [signedFrame_gram_entry U b hU, diagonal_apply_eq] at hp
  cases h : b i with
  | false => norm_num [h] at hp
  | true => rfl

private theorem signedFrame_exists_negative {r : ℕ} (hr : r < n) (U : Matˣ) (b : Fin n → Bool)
    (hU : U.valᴴ * signatureMatrix n r * U.val = diagonal (fun i => if b i then 1 else -1)) :
    ∃ i, b i = false := by
  by_contra! h
  have hb (i : Fin n) : b i = true := Bool.eq_true_of_not_eq_false (h i)
  have h₁ : U.valᴴ * signatureMatrix n r * U.val = 1 := by
    simp [hU, hb]
  let j : Fin n := ⟨r, hr⟩
  let x : Fin n → ℂ := Pi.single j 1
  let y : Fin n → ℂ := U⁻¹.val *ᵥ x
  have hy : U.val *ᵥ y = x := by simp [y, Matrix.mulVec_mulVec]
  have hgram := dotProduct_gram_mulVec U.val (signatureMatrix n r) y y
  rw [h₁, one_mulVec, hy] at hgram
  change star y ⬝ᵥ y = star (Pi.single j 1) ⬝ᵥ (signatureMatrix n r *ᵥ Pi.single j 1) at hgram
  rw [single_dotProduct_mulVec_single, signatureMatrix, diagonal_apply_eq] at hgram
  simp [j] at hgram
  have hnonneg : 0 ≤ (star y ⬝ᵥ y).re := by
    rw [re_star_dotProduct_self]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [hgram] at hnonneg
  norm_num at hnonneg

private theorem signedFrame_negative_unique {r : ℕ} (hr : n ≤ r + 1) (U : Matˣ)
    (b : Fin n → Bool)
    (hU : U.valᴴ * signatureMatrix n r * U.val = diagonal (fun i => if b i then 1 else -1))
    {i j : Fin n} (hi : b i = false) (hj : b j = false) : i = j := by
  by_contra hij
  apply false_of_nonpositive_orthogonal_pair (r := r) hr
      (v := U.val *ᵥ Pi.single i 1) (w := U.val *ᵥ Pi.single j 1)
  · intro a b hab
    have h : a • Pi.single i (1 : ℂ) + b • Pi.single j 1 = 0 := by
      apply eq_zero_of_unit_mulVec_eq_zero U
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul] using hab
    exact ⟨by simpa [Pi.single_apply, hij] using congrFun h i,
      by simpa [Pi.single_apply, Ne.symm hij] using congrFun h j⟩
  · rw [signedFrame_gram_entry U _ hU, diagonal_apply_eq]
    simp [hi]
  · rw [signedFrame_gram_entry U _ hU, diagonal_apply_eq]
    simp [hj]
  · rw [signedFrame_gram_entry U _ hU, diagonal_apply_ne _ hij]

private theorem signedFrame_permutation {r : ℕ} (hr : n ≤ r + 1) (U : Matˣ)
    (b : Fin n → Bool)
    (hU : U.valᴴ * signatureMatrix n r * U.val = diagonal (fun i => if b i then 1 else -1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, b (e i) = true ↔ i.val < r := by
  by_cases hdef : n ≤ r
  · exact ⟨Equiv.refl _, fun i => iff_of_true (signedFrame_definite hdef U b hU i)
      (i.isLt.trans_le hdef)⟩
  obtain ⟨j, hj⟩ := signedFrame_exists_negative (Nat.lt_of_not_ge hdef) U b hU
  let l : Fin n := ⟨r, Nat.lt_of_not_ge hdef⟩
  let e := Equiv.swap l j
  have hel : e l = j := Equiv.swap_apply_left _ _
  have hbelow (i : Fin n) : i.val < r ↔ i ≠ l := by
    have hi := i.isLt
    constructor
    · rintro h rfl
      exact (lt_irrefl r) h
    · intro h
      by_contra h'
      exact h (Fin.ext (by change i.val = r; omega))
  refine ⟨e, fun i => ?_⟩
  rw [hbelow]
  constructor
  · rintro hi rfl
    rw [hel, hj] at hi
    cases hi
  · intro hi
    cases h : b (e i) with
    | true => rfl
    | false =>
      have he := signedFrame_negative_unique hr U b hU h hj
      exact (hi (e.injective (he.trans hel.symm))).elim

/-- An elliptic semisimple similitude of a form with at most one negative
square is diagonalizable in a frame preserving the original signature
matrix. -/
def SignatureEllipticStandardFrameStatement (n r : ℕ) : Prop :=
  n ≤ r + 1 →
  ∀ (g : Matrix (Fin n) (Fin n) ℂ) (c : ℝ), c ≠ 0 →
    g * signatureAdjoint n r g = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c →
    Module.End.IsSemisimple g.toLin' →
    (∀ z ∈ g.charpoly.roots, Complex.normSq z = c) →
    ∃ (U : signatureUnitary n r) (d : Fin n → ℂ),
      g * U.val.val = U.val.val * diagonal d ∧ ∀ i, Complex.normSq (d i) = c

theorem signatureEllipticStandardFrame (r : ℕ) : SignatureEllipticStandardFrameStatement n r := by
  intro hr g c hc hg hss he
  obtain ⟨U, d, b, hU, hd, hgram⟩ := exists_signature_orthonormal_eigenbasis r g c hc hg hss he
  obtain ⟨e, he⟩ := signedFrame_permutation hr U b hgram
  let P := signaturePermutationUnit e
  have hframe : (U * P).valᴴ * signatureMatrix n r * (U * P).val = signatureMatrix n r := by
    calc
      _ = P.valᴴ * (U.valᴴ * signatureMatrix n r * U.val) * P.val := by
        simp only [Units.val_mul, Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := by
        rw [hgram, signaturePermutationUnit_gram, signatureMatrix]
        congr 1
        funext i
        simp [Function.comp_apply, he]
  refine ⟨⟨U * P, mem_signatureUnitary_of_conjTranspose_mul (U * P) hframe⟩, d ∘ e,
    ?_, fun i => hd (e i)⟩
  change g * (U.val * P.val) = (U.val * P.val) * diagonal (d ∘ e)
  rw [← mul_assoc, hU, mul_assoc, diagonal_mul_signaturePermutationUnit, ← mul_assoc]

end Langlands.Shimura
