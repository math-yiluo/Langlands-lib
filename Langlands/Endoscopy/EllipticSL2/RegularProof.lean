import Langlands.Endoscopy.EllipticSL2.Regular

/-! # Commutants and simultaneous diagonalization of norm-one matrices -/

open scoped MatrixGroups QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

universe u

section Ring

variable {R : Type u} [CommRing R] {d : R} (z : Torus d)

/-- A norm-one unit has its quadratic conjugate as inverse, even over a test ring. -/
theorem torus_inv_eq_star : z.val.inv = star z.val.val := by
  have hn : Algebra.norm R z.val.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp z.property)
  apply Units.inv_eq_of_mul_eq_one_right (u := z.val)
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← norm_eq, hn, map_one]

/-- The two entries of the first row determine every matrix commuting with a regular point. -/
theorem commute_embed_val_iff (hb : IsUnit z.val.val.im) (M : Matrix (Fin 2) (Fin 2) R) :
    Commute M (embed d z).val ↔ ∃! w : Extension d, matrix d w = M := by
  constructor
  · intro h
    have h₀ := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 0 0) h.eq
    have h₁ := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 0 1) h.eq
    simp [embed_val, matrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    have h₁₀ : d * M 0 1 = M 1 0 := by
      apply hb.mul_left_cancel
      rw [mul_comm (M 0 0), add_right_inj] at h₀
      rw [← h₀]
      ac_rfl
    have h₁₁ : M 0 0 = M 1 1 := by
      rw [mul_comm (M 0 1), add_comm (M 0 0 * _), add_right_inj, mul_comm (M 0 0)] at h₁
      exact hb.mul_left_cancel h₁
    let w : Extension d := ⟨M 0 0, M 0 1⟩
    have hw : matrix d w = M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrix_apply, w, h₁₀, h₁₁]
    exact ⟨w, hw, fun y hy => matrix_injective d (hy.trans hw.symm)⟩
  · rintro ⟨w, rfl, -⟩
    exact (Commute.all w z.val.val).map (matrix d)

/-- The determinant of a commuting invertible matrix makes its parameter a unit. -/
theorem commute_toGL_embed_iff (hb : IsUnit z.val.val.im) (g : GL (Fin 2) R) :
    Commute g (Matrix.SpecialLinearGroup.toGL (embed d z)) ↔
      ∃! w : (Extension d)ˣ, matrix d w.val = g.val := by
  constructor
  · intro h
    obtain ⟨w, hw, hu⟩ := (commute_embed_val_iff z hb g.val).mp (congrArg Units.val h.eq)
    have hw' : IsUnit w := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← norm_eq, ← det_matrix, hw,
        ← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit _
    exact ⟨hw'.unit, hw, fun y hy => Units.ext (hu y.val hy)⟩
  · rintro ⟨w, hw, -⟩
    apply Units.ext
    change g.val * (embed d z).val = (embed d z).val * g.val
    rw [← hw]
    exact (Commute.all w.val z.val.val).map (matrix d)

/-- In determinant one the parameter belongs to the kernel of the norm. -/
theorem commute_embed_iff (hb : IsUnit z.val.val.im) (g : SL(2, R)) :
    Commute g (embed d z) ↔ ∃! w : Torus d, embed d w = g := by
  constructor
  · intro h
    obtain ⟨w, hw, -⟩ := (commute_toGL_embed_iff z hb _).mp (h.map Matrix.SpecialLinearGroup.toGL)
    change matrix d w.val = g.val at hw
    have hmem : w ∈ Torus d := by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      change Algebra.norm R w.val = 1
      rw [← det_matrix, hw, g.det_coe]
    have he : embed d ⟨w, hmem⟩ = g := Subtype.ext hw
    exact ⟨⟨w, hmem⟩, he, fun y hy => embed_injective d (hy.trans he.symm)⟩
  · rintro ⟨w, rfl, -⟩
    exact (Commute.all w z).map (embed d)

/-- The two eigenvector identities hold before any invertibility assumption on the
change of basis. The second column can be rescaled by an arbitrary factor. -/
theorem embed_eigenvectors (c : Extension d) :
    (Matrix.SpecialLinearGroup.map (algebraMap R (Extension d)) (embed d z)).val *
        !![1, c; ω, -ω * c] =
      !![1, c; ω, -ω * c] * !![z.val.val, 0; 0, z.val.inv] := by
  rw [torus_inv_eq_star, Matrix.SpecialLinearGroup.map_apply_coe, embed_val, matrix_apply]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Ring

section Field

variable {F : Type u} [Field F] {d : F}

/-- The imaginary coordinate vanishes precisely when the two eigenvalues coincide. -/
theorem im_ne_zero_iff_ne_inv [CharZero F] (z : Torus d) :
    z.val.val.im ≠ 0 ↔ z.val.val ≠ z.val.inv := by
  rw [torus_inv_eq_star, ne_eq, ne_eq, not_iff_not, QuadraticAlgebra.ext_iff]
  simp [eq_neg_iff_add_eq_zero, ← two_mul]

/-- One change of basis in `SL₂` diagonalizes the whole torus over the quadratic field. -/
theorem exists_diagonalizer [CharZero F] (d : F) [Fact (¬ IsSquare d)] :
    ∃ g : SL(2, Extension d), ∀ z : Torus d,
      (g⁻¹ * Matrix.SpecialLinearGroup.map (algebraMap F (Extension d)) (embed d z) * g).val =
        !![z.val.val, 0; 0, z.val.inv] := by
  have hω : (ω : Extension d) ≠ 0 := by
    intro h
    simpa using congrArg QuadraticAlgebra.im h
  let c := (-(2 : Extension d) * ω)⁻¹
  have hdet : (!![1, c; ω, -ω * c] : Matrix (Fin 2) (Fin 2) (Extension d)).det = 1 := by
    rw [Matrix.det_fin_two_of]
    calc
      _ = (-(2 : Extension d) * ω) * c := by ring
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hω)
  let g : SL(2, Extension d) := ⟨!![1, c; ω, -ω * c], hdet⟩
  refine ⟨g, fun z => ?_⟩
  have h : (Matrix.SpecialLinearGroup.map (algebraMap F (Extension d)) (embed d z)).val *
      g.val = g.val * !![z.val.val, 0; 0, z.val.inv] := embed_eigenvectors z c
  rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h,
    ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- The determinant at a ground-field scalar is the norm of a nonzero difference. -/
theorem det_embed_sub_scalar_ne_zero [Fact (¬ IsSquare d)] (z : Torus d)
    (hb : z.val.val.im ≠ 0) (a : F) :
    ((embed d z).val - a • (1 : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by
  have hm : matrix d (z.val.val - algebraMap F (Extension d) a) =
      (embed d z).val - a • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [map_sub, (matrix d).commutes, Algebra.algebraMap_eq_smul_one, embed_val]
  rw [← hm, det_matrix, norm_eq, ne_eq, QuadraticAlgebra.norm_eq_zero_iff_eq_zero, sub_eq_zero]
  intro h
  exact hb (congrArg QuadraticAlgebra.im h)

end Field

/-- The full commutants over test rings, simultaneous diagonalization and ellipticity. -/
theorem regular : RegularStatement.{u} := by
  constructor
  · intro R _ d z hb
    exact ⟨commute_embed_val_iff z hb, commute_toGL_embed_iff z hb, commute_embed_iff z hb⟩
  · intro F _ _ d _
    exact ⟨exists_diagonalizer d, fun z => ⟨im_ne_zero_iff_ne_inv z, det_embed_sub_scalar_ne_zero z⟩⟩

end Langlands.Endoscopy.EllipticSL2
