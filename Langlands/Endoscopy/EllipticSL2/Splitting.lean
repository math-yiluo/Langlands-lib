import Langlands.Endoscopy.EllipticSL2.Factors

/-! # A pinned diagonalizer and the quadratic splitting term for SL₂ -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Matrix.SpecialLinearGroup Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

section Matrices

variable {K : Type} [Field K] [CharZero K]

/-- The two ordered eigenvectors, normalized to determinant one. -/
def eigenbasis (u : K) (hu : u ≠ 0) : SL(2, K) :=
  ⟨!![1, -(2 * u)⁻¹; u, 1 / 2], by
    rw [Matrix.det_fin_two_of]
    field_simp
    ring⟩

/-- The simple Tits representative for the upper root vector scaled by `t`. -/
def tits (t : K) (ht : t ≠ 0) : SL(2, K) :=
  ⟨!![0, t; -t⁻¹, 0], by simp [Matrix.det_fin_two_of, ht]⟩

omit [CharZero K] in
theorem tits_val (t : K) (ht : t ≠ 0) : (tits t ht).val =
    !![1, t; 0, 1] * !![1, 0; -t⁻¹, 1] * !![1, t; 0, 1] := by
  simp [tits, ht]

theorem eigenbasis_descent (u : K) (hu : u ≠ 0) :
    (eigenbasis u hu)⁻¹ * eigenbasis (-u) (neg_ne_zero.mpr hu) =
      tits ((2 * u)⁻¹) (inv_ne_zero (mul_ne_zero (by norm_num) hu)) := by
  rw [inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eigenbasis, tits] <;> field_simp

/-- The Langlands–Shelstad product at the automorphism taking `u` to `−u`,
in split torus coordinates, for a-datum `a` and pinning scale `t`. -/
def splittingTerm (u a t : K) (hu : u ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) : SL(2, K) :=
  diag2 a ha * tits t ht * ((eigenbasis u hu)⁻¹ * eigenbasis (-u) (neg_ne_zero.mpr hu))⁻¹

theorem splittingTerm_eq (u a t : K) (hu : u ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) :
    splittingTerm u a t hu ha ht = diag2 (a * t * (2 * u))
      (mul_ne_zero (mul_ne_zero ha ht) (mul_ne_zero (by norm_num) hu)) := by
  rw [splittingTerm, eigenbasis_descent, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2_coe', diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tits] <;> field_simp

theorem splittingTerm_standard (u t : K) (hu : u ≠ 0) (ht : t ≠ 0) :
    splittingTerm u (2 * u) t hu (mul_ne_zero (by norm_num) hu) ht =
      diag2 (4 * u ^ 2 * t) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) ht) := by
  rw [splittingTerm_eq]
  congr 1
  ring

theorem splittingTerm_half (u : K) (hu : u ≠ 0) :
    splittingTerm u u 1 hu hu one_ne_zero =
      diag2 (2 * u ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) := by
  rw [splittingTerm_eq]
  congr 1
  ring

end Matrices

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : F}

/-- Evaluation at a chosen embedding has the expected coordinates. -/
theorem eval_extension (τ : Extension d →ₐ[F] K) (x : Extension d) :
    τ x = algebraMap F K x.re + algebraMap F K x.im * τ ω := by
  conv_lhs => rw [← QuadraticAlgebra.re_smul_add_im_smul x]
  simp [Algebra.smul_def]

theorem eval_omega_sq (τ : Extension d →ₐ[F] K) : τ ω ^ 2 = algebraMap F K d := by
  rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem eval_omega_ne_zero (τ : Extension d →ₐ[F] K) [Fact (¬ IsSquare d)] : τ ω ≠ 0 := by
  have hd : d ≠ 0 := fun e => (Fact.out : ¬ IsSquare d) (e.symm ▸ IsSquare.zero)
  intro h
  exact hd ((algebraMap F K).injective (by rw [← eval_omega_sq τ, h, map_zero, zero_pow (by decide)]))

variable [Fact (¬ IsSquare d)]

theorem splittingTerm_galois [CharZero K] (τ : Extension d →ₐ[F] K)
    (σ : K ≃ₐ[F] K) (hσ : σ (τ ω) = -τ ω) (t : Fˣ) :
    let u := τ ω
    let hu := eval_omega_ne_zero τ
    let g := eigenbasis u hu
    let ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
    (diag2 (2 * u) (mul_ne_zero (by norm_num) hu) * tits (algebraMap F K t) ht *
      (g⁻¹ * Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom g)⁻¹).val 0 0 =
      algebraMap F K (4 * d * (t : F)) := by
  intro u hu g ht
  have he : Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom g =
      eigenbasis (-u) (neg_ne_zero.mpr hu) := by
    apply Subtype.ext
    change g.val.map σ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, u, eigenbasis, hσ, map_ofNat]
  rw [he]
  change (splittingTerm u (2 * u) _ hu _ ht).val 0 0 = _
  rw [splittingTerm_standard, diag2_coe']
  simp [u, eval_omega_sq, map_ofNat]

theorem eigenbasis_diagonalizes [CharZero K] (τ : Extension d →ₐ[F] K) (z : Torus d) :
    let g := eigenbasis (τ ω) (eval_omega_ne_zero τ)
    g⁻¹ * Matrix.SpecialLinearGroup.map (algebraMap F K) (embed d z) * g =
      diag2 (τ z.val.val) ((map_ne_zero_iff _ τ.injective).mpr z.val.ne_zero) := by
  intro g
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  have h : (τ z.val.val)⁻¹ = τ (star z.val.val) := by
    rw [← torus_inv_val]
    change _ = τ (↑(z.val⁻¹) : Extension d)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  rw [coe_mul, coe_mul, diag2_coe', h, eval_extension τ z.val.val, eval_extension τ (star z.val.val)]
  have hu := eval_omega_ne_zero τ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, eigenbasis, map_apply_coe, embed_val, matrix_apply, Matrix.mul_apply,
      Fin.sum_univ_two, ← eval_omega_sq τ] <;>
    field_simp <;> ring

/-- Quadratic sign of a norm in the field model. -/
theorem normWeight_norm [CharZero F] (x : Extension d) (hx : x ≠ 0) : normWeight d x.norm = 1 := by
  rw [← norm_eq]
  change normWeight d (↑(Units.map (Algebra.norm F (S := Extension d)) (Units.mk0 x hx)) : F) = 1
  rw [normWeight_unit, normSign]
  exact ite_eq_left (by exact ⟨_, rfl⟩)

theorem normWeight_splitting [CharZero F] (hl : LocalClasses d) (t : F) :
    normWeight d (4 * d * t) = normWeight d (-1) * normWeight d t := by
  have hn : normWeight d (-(4 * d)) = 1 := by
    have he : (⟨0, 2⟩ : Extension d).norm = -(4 * d) := by
      simp [QuadraticAlgebra.norm_def]
      ring
    rw [← he]
    exact normWeight_norm _ (by intro h; simpa using congrArg QuadraticAlgebra.im h)
  rw [show 4 * d * t = -1 * (-(4 * d)) * t by ring, normWeight_mul hl, normWeight_mul hl, hn,
    mul_one]

end Langlands.Endoscopy.EllipticSL2
