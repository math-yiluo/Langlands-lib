import Langlands.Algebra.RankOneMatrixIwasawa
import Langlands.Shimura.Unitary.Signature
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The Witt basis for the Harris signature -/

set_option autoImplicit false

open scoped Matrix

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

variable {ι : Type*} [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- Sum and difference of the two isotropic coordinates give one positive and one negative
coordinate for the signature form. The other coordinates are fixed. -/
def wittBasis {a b : ι} (hab : a ≠ b) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun x i := if i = a then x a + x b else if i = b then x a - x b else x i
  invFun x i := if i = a then (x a + x b) / 2 else if i = b then (x a - x b) / 2 else x i
  left_inv x := by
    funext i
    by_cases ha : i = a
    · subst i
      simp [hab.symm]
    by_cases hb : i = b
    · subst i
      simp [hab.symm]
    simp [ha, hb]
  right_inv x := by
    funext i
    by_cases ha : i = a
    · subst i
      simp [hab.symm]
      ring
    by_cases hb : i = b
    · subst i
      simp [hab.symm]
      ring
    simp [ha, hb]
  map_add' x y := by
    funext i
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb, hab.symm] <;> abel
  map_smul' c x := by
    funext i
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb, mul_add, mul_sub]

/-- The diagonal signature involution with negative coordinate `b`. -/
def signatureAt (b : ι) : Mat :=
  Matrix.diagonal fun i => if i = b then -1 else 1

variable [Fintype ι]

/-- Conjugation of matrices from the Witt coordinates to the signature coordinates. -/
def wittConjugation {a b : ι} (hab : a ≠ b) : Mat ≃ₐ[ℂ] Mat :=
  (Matrix.toLinAlgEquiv'.trans ((wittBasis hab).conjAlgEquiv ℂ)).trans
    Matrix.toLinAlgEquiv'.symm

private theorem wittBasis_swap {a b : ι} (hab : a ≠ b) (x : ι → ℂ) :
    wittBasis hab (x ∘ Equiv.swap a b) = signatureAt b *ᵥ wittBasis hab x := by
  funext i
  rw [signatureAt, Matrix.mulVec_diagonal]
  by_cases ha : i = a
  · subst i
    simp [wittBasis, hab, add_comm]
  by_cases hb : i = b
  · subst i
    simp [wittBasis, hab.symm, neg_sub]
  simp [wittBasis, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem wittConjugation_swapMatrix {a b : ι} (hab : a ≠ b) :
    wittConjugation hab ((Equiv.swap a b).permMatrix ℂ) = signatureAt b := by
  change Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' ((Equiv.swap a b).permMatrix ℂ))) = _
  apply (AlgEquiv.symm_apply_eq _).mpr
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (wittBasis hab).surjective y
  simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply, Matrix.permMatrix_mulVec]
  exact wittBasis_swap hab x

private theorem swapMatrix_mul_apply (a b : ι) (X : Mat) (i j : ι) :
    ((Equiv.swap a b).permMatrix ℂ * X) i j = X (Equiv.swap a b i) j := by
  rw [PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

private theorem mul_swapMatrix_apply (a b : ι) (X : Mat) (i j : ι) :
    (X * (Equiv.swap a b).permMatrix ℂ) i j = X i (Equiv.swap a b j) := by
  rw [PEquiv.mul_toMatrix_apply, ← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply, Equiv.symm_swap]

private theorem mem_compact_iff_commute_swapMatrix (a b : ι) (X : Mat) :
    X ∈ compact a b ↔ Commute X ((Equiv.swap a b).permMatrix ℂ) := by
  rw [mem_compact, commute_iff_eq]
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun A : Mat => A i (Equiv.swap a b j)) h
    simpa only [swapCoordinates_apply, Equiv.swap_apply_self, swapMatrix_mul_apply,
      mul_swapMatrix_apply] using hij.symm
  · intro h
    ext i j
    have hij := congrArg (fun A : Mat => A i (Equiv.swap a b j)) h
    simpa only [swapCoordinates_apply, Equiv.swap_apply_self, swapMatrix_mul_apply,
      mul_swapMatrix_apply] using hij.symm

theorem mem_compact_iff_commute_wittConjugation {a b : ι} (hab : a ≠ b) (X : Mat) :
    X ∈ compact a b ↔ Commute (wittConjugation hab X) (signatureAt b) := by
  rw [mem_compact_iff_commute_swapMatrix, ← wittConjugation_swapMatrix hab,
    commute_iff_eq, commute_iff_eq, ← map_mul, ← map_mul]
  exact ⟨congrArg (wittConjugation hab), fun h => (wittConjugation hab).injective h⟩

end Langlands.Algebra.RankOneMatrix

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

theorem signatureAt_last_eq_harrisSignature (r : ℕ) :
    signatureAt (Fin.last (r + 1)) = signatureMatrix (r + 2) (r + 1) := by
  rw [signatureAt, signatureMatrix]
  congr 1
  funext i
  by_cases hi : i = Fin.last (r + 1)
  · subst i
    simp
  have hlt : i.val < r + 1 := by
    have hne : i.val ≠ r + 1 := fun h => hi (Fin.ext h)
    have := i.isLt
    omega
  simp [hi, hlt]

end Langlands.Shimura
