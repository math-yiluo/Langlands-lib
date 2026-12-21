import Langlands.Endoscopy.EllipticSL2.Factors
import Langlands.Endoscopy.EllipticSL2.Conjugacy

/-! # The ordered Labesse–Langlands factor and the change of basis -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Langlands.LocalClassField Matrix.SpecialLinearGroup

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F}

/-- Multiplication in the ordered basis `(1, η)` with `η² = d`. -/
def llEmbed (z : Torus d) : SL(2, F) :=
  ⟨!![z.val.val.re, d * z.val.val.im; z.val.val.im, z.val.val.re], by
    rw [Matrix.det_fin_two_of, mul_comm (d * z.val.val.im)]
    have he := (embed d z).property
    rw [embed_val, matrix_apply, Matrix.det_fin_two_of] at he
    exact he⟩

/-- The basis permutation from `(η, 1)` to `(1, η)`. -/
def basisSwap (F : Type) [Field F] : GL (Fin 2) F :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

theorem det_basisSwap : Matrix.GeneralLinearGroup.det (basisSwap F) = -1 := by
  apply Units.ext
  change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F).det = -1
  simp [Matrix.det_fin_two_of]

theorem conjugate_embed (z : Torus d) :
    basisSwap F * toGL (embed d z) * (basisSwap F)⁻¹ = toGL (llEmbed z) := by
  apply Units.ext
  change !![0, 1; 1, 0] * matrix d z.val.val * !![0, 1; 1, 0] =
    !![z.val.val.re, d * z.val.val.im; z.val.val.im, z.val.val.re]
  simp [matrix_apply]

theorem eigenvalue_difference (x : Extension d) :
    x - star x = algebraMap F (Extension d) (2 * x.im) * ω := by
  ext <;> simp
  ring

theorem eigenvalue_difference_sq (x : Extension d) :
    (x - star x) ^ 2 = algebraMap F (Extension d) (4 * d * x.im ^ 2) := by
  rw [eigenvalue_difference, mul_pow, sq (ω : Extension d),
    QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp only [map_zero, zero_mul, add_zero, ← map_pow, ← map_mul]
  congr 1
  ring

theorem eigenvalue_ratio [CharZero F] [Fact (¬ IsSquare d)] (x r : Extension d) (hr : r.im ≠ 0) :
    (x - star x) / (r - star r) = algebraMap F (Extension d) (x.im / r.im) := by
  have ho : (ω : Extension d) ≠ 0 := by
    intro h
    simpa using congrArg QuadraticAlgebra.im h
  have he : algebraMap F (Extension d) (2 * r.im) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (Extension d)).injective).mpr (mul_ne_zero (by norm_num) hr)
  rw [eigenvalue_difference, eigenvalue_difference, div_eq_iff (mul_ne_zero he ho),
    ← mul_assoc, ← map_mul, show x.im / r.im * (2 * r.im) = 2 * x.im by field_simp]

variable [Fact (¬ IsSquare d)] (v : AbsoluteValue F ℝ) (L : ℂ)

/-- The regular nonsplit `d(γ)` in determinant one. The reference `r` belongs to
`Eˣ` and can have arbitrary norm. Its eigenvalues use the same order as those of `z`. -/
def llFactor (r : (Extension d)ˣ) (z : Torus d) : ℂ :=
  L * normWeight d (z.val.val.im / r.val.im) *
    (Real.sqrt (v (4 * d * z.val.val.im ^ 2)) : ℂ)

theorem llFactor_eq_base (hl : LocalClasses d) (r : (Extension d)ˣ)
    {z : Torus d} (hz : z.val.val.im ≠ 0) :
    llFactor v L r z = normWeight d r.val.im * baseFactor v L z := by
  have h : Matches z (embed d z) := ⟨hz, rfl⟩
  rw [llFactor, normWeight_div hl, baseFactor, rootFactor, h.trace_sq_sub_four]
  ring

private theorem trace_conjugate (γ δ : SL(2, F)) (g : GL (Fin 2) F)
    (hg : g⁻¹ * toGL γ * g = toGL δ) : δ.val.trace = γ.val.trace := by
  change (toGL δ).val.trace = (toGL γ).val.trace
  rw [← hg, Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc, mul_inv_cancel,
    one_mul]

theorem classSign_ll (hl : LocalClasses d) {z : Torus d} (hz : z.val.val.im ≠ 0)
    {δ : SL(2, F)} (g : GL (Fin 2) F) (hg : g⁻¹ * toGL (llEmbed z) * g = toGL δ) :
    Matches z δ ∧ classSign z δ = normWeight d (-1) * normSign (Extension d)
      (Matrix.GeneralLinearGroup.det g) := by
  have ht : δ.val.trace = (embed d z).val.trace := by
    rw [trace_conjugate _ _ g hg, Matrix.trace_fin_two, Matrix.trace_fin_two]
    rfl
  refine ⟨⟨hz, ht⟩, ?_⟩
  have h : (g⁻¹ * basisSwap F) * toGL (embed d z) * (g⁻¹ * basisSwap F)⁻¹ = toGL δ := by
    rw [mul_inv_rev, inv_inv, mul_assoc g⁻¹, ← mul_assoc, mul_assoc g⁻¹, conjugate_embed, hg]
  have e := (((hl.2 z hz).1 ⟨δ, ht⟩).2 _ h).2
  change classSign z δ = _ at e
  rw [e, map_mul, map_inv, det_basisSwap, ← normWeight_unit, Units.val_mul, Units.val_neg,
    Units.val_one, Units.val_inv_eq_inv_val, ← one_div, normWeight_mul hl, normWeight_div hl,
    normWeight_one, one_mul, normWeight_unit, mul_comm]

/-- The full change of normalization on a rational orbit, with the inverse
conjugation convention of Labesse and Langlands. -/
theorem llFactor_weighted (hl : LocalClasses d) (r : (Extension d)ˣ)
    {z : Torus d} (hz : z.val.val.im ≠ 0) {δ : SL(2, F)} (g : GL (Fin 2) F)
    (hg : g⁻¹ * toGL (llEmbed z) * g = toGL δ) :
    llFactor v L r z * normSign (Extension d) (Matrix.GeneralLinearGroup.det g) =
      normWeight d (-r.val.im) * factor v L z δ := by
  obtain ⟨hm, hs⟩ := classSign_ll hl hz g hg
  rw [llFactor_eq_base v L hl r hz, factor, ite_eq_left hm, hs, ← neg_one_mul r.val.im,
    normWeight_mul hl]
  linear_combination -normWeight d r.val.im * baseFactor v L z *
    normSign (Extension d) (Matrix.GeneralLinearGroup.det g) *
    normWeight_sq (d := d) (neg_ne_zero.mpr one_ne_zero)

/-- Every matching pair admits a Labesse–Langlands representative. The reference
with second coefficient `−1` cancels the sign of the basis permutation. -/
theorem exists_ll_weight [CharZero F] (hc : ConjugacyStatement.{0,0}) (hl : LocalClasses d)
    {z : Torus d} {δ : SL(2, F)} (h : Matches z δ) :
    ∃ g : GL (Fin 2) F, g⁻¹ * toGL (llEmbed z) * g = toGL δ ∧
      ∀ r : (Extension d)ˣ, r.val.im = -1 →
        llFactor v L r z * normSign (Extension d) (Matrix.GeneralLinearGroup.det g) =
          factor v L z δ := by
  obtain ⟨a, ha⟩ := ((hc F d z h.1).2.1 δ).mp h.2
  let g := basisSwap F * a⁻¹
  have hg : g⁻¹ * toGL (llEmbed z) * g = toGL δ := by
    rw [← conjugate_embed, ← ha]
    dsimp [g]
    group
  refine ⟨g, hg, fun r hr => ?_⟩
  rw [llFactor_weighted v L hl r h.1 g hg, hr, neg_neg, normWeight_one, one_mul]

end Langlands.Endoscopy.EllipticSL2
