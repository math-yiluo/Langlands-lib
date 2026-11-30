import Langlands.BaseChange.WeylIntegrationData
import Langlands.Representation.Whittaker.Iwasawa
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # The Weyl discriminant of `GL_n` in terms of eigenvalues

The Weyl discriminant `weylDiscriminant γ` is invariant under conjugation and under field
homomorphisms, and at a diagonal matrix `diag(d)` it equals `∏_{i ≠ j} (1 - d_i / d_j)`.
Consequently, if `h⁻¹ φ(γ) h = diag(d)` over an extension, then
`φ (weylDiscriminant γ) = ∏_{i ≠ j} (1 - d_i / d_j)`. See the paired Markdown.
-/

noncomputable section

open Polynomial

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.GeneralLinear

universe u v

variable {F : Type u} [Field F] {n : ℕ}

/-- The standard-basis coordinates of a square matrix are its entries. -/
theorem stdBasis_repr_apply (X : Matrix (Fin n) (Fin n) F) (p : Fin n × Fin n) :
    (Matrix.stdBasis F (Fin n) (Fin n)).repr X p = X p.1 p.2 := by
  simp [Matrix.stdBasis]

/-- The matrix of `Ad(γ) - 1` in the standard basis of matrix units. -/
theorem toMatrix_linearAdjoint_sub_one_apply (γ : GeneralLinear n F) (p q : Fin n × Fin n) :
    LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
        (linearAdjoint γ - LinearMap.id) p q =
      (γ : Matrix (Fin n) (Fin n) F) p.1 q.1 *
          ((γ⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) q.2 p.2 -
        if p = q then 1 else 0 := by
  rw [LinearMap.toMatrix_apply, stdBasis_repr_apply, Matrix.stdBasis_eq_single]
  change ((γ : Matrix (Fin n) (Fin n) F) *
      (Matrix.single q.1 q.2 (1 : F) * ((γ⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) -
        Matrix.single q.1 q.2 (1 : F)) p.1 p.2 = _
  rw [Matrix.sub_apply]
  congr 1
  · simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  · rw [Matrix.single_apply]
    by_cases h : p = q
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h (Prod.ext h1.symm h2.symm)

/-- The Weyl discriminant is invariant under conjugation. -/
theorem weylDiscriminant_conj (u γ : GeneralLinear n F) :
    weylDiscriminant (u * γ * u⁻¹) = weylDiscriminant γ := by
  let e : Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
    LinearEquiv.ofLinearMap (linearAdjoint u) (linearAdjoint u⁻¹)
      (LinearMap.ext fun X => by simp [linearAdjoint, mul_assoc])
      (LinearMap.ext fun X => by simp [linearAdjoint, mul_assoc])
  have hconj : e.conj (linearAdjoint γ - LinearMap.id) =
      linearAdjoint (u * γ * u⁻¹) - LinearMap.id := by
    apply LinearMap.ext
    intro X
    simp [e, LinearEquiv.conj_apply, linearAdjoint, mul_assoc, mul_sub, sub_mul]
  rw [weylDiscriminant, weylDiscriminant, ← hconj, LinearEquiv.charpoly_conj]

/-- The Weyl discriminant commutes with ring homomorphisms of fields. -/
theorem map_weylDiscriminant {E : Type v} [Field E] (φ : F →+* E) (γ : GeneralLinear n F) :
    φ (weylDiscriminant γ) = weylDiscriminant (Matrix.GeneralLinearGroup.map φ γ) := by
  have hF := LinearMap.charpoly_toMatrix (linearAdjoint γ - LinearMap.id)
    (Matrix.stdBasis F (Fin n) (Fin n))
  have hE := LinearMap.charpoly_toMatrix
    (linearAdjoint (Matrix.GeneralLinearGroup.map φ γ) - LinearMap.id)
    (Matrix.stdBasis E (Fin n) (Fin n))
  have hmat : LinearMap.toMatrix (Matrix.stdBasis E (Fin n) (Fin n))
      (Matrix.stdBasis E (Fin n) (Fin n))
        (linearAdjoint (Matrix.GeneralLinearGroup.map φ γ) - LinearMap.id) =
      (LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n))
        (Matrix.stdBasis F (Fin n) (Fin n)) (linearAdjoint γ - LinearMap.id)).map φ := by
    ext p q
    rw [Matrix.map_apply, toMatrix_linearAdjoint_sub_one_apply,
      toMatrix_linearAdjoint_sub_one_apply, ← Matrix.GeneralLinearGroup.map_inv,
      Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply, map_sub,
      map_mul]
    split_ifs <;> simp
  rw [weylDiscriminant, weylDiscriminant, ← hF, ← hE, hmat, Matrix.charpoly_map,
    Polynomial.coeff_map]

/-- The Weyl discriminant of a diagonal matrix `diag(d)` is `∏_{i ≠ j} (1 - d_i / d_j)`. -/
theorem weylDiscriminant_diagonalUnits (d : Fin n → Fˣ) :
    weylDiscriminant (Iwasawa.diagonalUnits d) =
      ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - (d p.1 : F) / d p.2) := by
  classical
  let lam : Fin n × Fin n → F := fun p => (d p.1 : F) / d p.2 - 1
  have hmat : LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n))
      (Matrix.stdBasis F (Fin n) (Fin n))
        (linearAdjoint (Iwasawa.diagonalUnits d) - LinearMap.id) = Matrix.diagonal lam := by
    ext p q
    rw [toMatrix_linearAdjoint_sub_one_apply, ← map_inv, Iwasawa.diagonalUnits_val,
      Iwasawa.diagonalUnits_val, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    by_cases h : p = q
    · subst h
      simp [lam, div_eq_mul_inv]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h1 : p.1 = q.1
      · have h2 : q.2 ≠ p.2 := fun h2 => h (Prod.ext h1 h2.symm)
        simp [h2]
      · simp [h1]
  have hdiag : ∏ p ∈ (Finset.univ : Finset (Fin n)).diag, (X - C (lam p)) = X ^ n := by
    rw [Finset.prod_congr rfl (g := fun _ => X)]
    · rw [Finset.prod_const, Finset.diag_card, Finset.card_univ, Fintype.card_fin]
    · intro p hp
      rw [Finset.mem_diag] at hp
      simp [lam, hp.2]
  have hchar : (Matrix.diagonal lam).charpoly =
      (∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (X - C (lam p))) * X ^ n := by
    rw [Matrix.charpoly_diagonal, ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.prod_union (Finset.disjoint_diag_offDiag _), hdiag,
      mul_comm]
  rw [weylDiscriminant, ← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)),
    hmat, hchar]
  rw [Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [lam]

/-- If `h⁻¹ φ(γ) h = diag(d)` over a field `E`, then `φ` maps the Weyl discriminant of `γ` to
`∏_{i ≠ j} (1 - d_i / d_j)`. -/
theorem map_weylDiscriminant_eq_prod_of_conj {E : Type v} [Field E] (φ : F →+* E)
    (γ : GeneralLinear n F) (h : GeneralLinear n E) (d : Fin n → Eˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map φ γ * h = Iwasawa.diagonalUnits d) :
    φ (weylDiscriminant γ) =
      ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - (d p.1 : E) / d p.2) := by
  rw [map_weylDiscriminant, ← weylDiscriminant_diagonalUnits, ← hd]
  have := weylDiscriminant_conj h⁻¹ (Matrix.GeneralLinearGroup.map φ γ)
  rw [inv_inv] at this
  exact this.symm

end Langlands.BaseChange
