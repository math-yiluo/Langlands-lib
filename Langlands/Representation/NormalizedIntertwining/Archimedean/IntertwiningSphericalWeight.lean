import Langlands.Representation.Archimedean.ComplexGramFormula
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible

/-!
# Spherical weights on archimedean general linear groups

For a real exponent vector `e` the spherical weight `φ_e(g) = ∏_p ‖a_p‖ ^ e_p`, where
`g = diag(a) u k` is an Iwasawa decomposition, is defined on all of `GL_N(F)` through the
Gram determinants `G_i(g) = det (g g^*)` of the rows and columns `≥ i`:
`φ_e = ∏_p (G_p / G_{p+1}) ^ (e_p / 2)`. See the paired Markdown.
-/

noncomputable section

open scoped Matrix ComplexConjugate

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace SphericalWeight

variable {F : Type} [RCLike F] {N : ℕ}

/-- The Gram determinant `det (x x^*)` of the rows `i, …, N-1` of `x`, as a real number. -/
def gramDet (i : ℕ) (x : Matrix (Fin N) (Fin N) F) : ℝ :=
  RCLike.re (ComplexGramFormula.gram i x (x.map (starRingEnd F)))

theorem continuous_gramDet (i : ℕ) : Continuous (gramDet (F := F) (N := N) i) := by
  have hG : Continuous (fun x : Matrix (Fin N) (Fin N) F =>
      ComplexGramFormula.paddedGram i x (x.map (starRingEnd F))) := by
    refine continuous_matrix fun p q => ?_
    simp only [ComplexGramFormula.paddedGram, Matrix.of_apply]
    split_ifs
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
      exact continuous_finsetSum _ fun l _ =>
        (continuous_apply_apply p l).mul (RCLike.continuous_conj.comp (continuous_apply_apply q l))
    · exact continuous_const
  exact RCLike.continuous_re.comp hG.matrix_det

theorem diagonalTail_map (f : F →+* F) (i : ℕ) (b : Matrix (Fin N) (Fin N) F) :
    GramFormula.diagonalTail i (b.map f) = f (GramFormula.diagonalTail i b) := by
  simp only [GramFormula.diagonalTail, map_prod, Matrix.map_apply]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- For `b` upper triangular and `κ` unitary, `G_i(b κ) = ‖∏_{l ≥ i} b_{ll}‖²`. -/
theorem gramDet_mul {b κ : Matrix (Fin N) (Fin N) F} (hb : b.IsUpperTriangular)
    (hκ : κ * star κ = 1) (i : ℕ) :
    gramDet i (b * κ) = ‖GramFormula.diagonalTail i b‖ ^ 2 := by
  have hbc : (b.map (starRingEnd F)).IsUpperTriangular := fun p q h => by
    simp [Matrix.map_apply, hb h]
  have hκc : κ * Matrix.transpose (κ.map (starRingEnd F)) = 1 := by
    rw [← hκ]
    congr 1
  rw [gramDet, Matrix.map_mul, ComplexGramFormula.gram_mul hb hbc hκc, diagonalTail_map,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem diagonalTail_ne_zero {b : Matrix (Fin N) (Fin N) F} (hb : ∀ l, b l l ≠ 0) (i : ℕ) :
    GramFormula.diagonalTail i b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun l _ => by
    split_ifs
    · exact hb l
    · exact one_ne_zero

theorem diagonalTail_succ (b : Matrix (Fin N) (Fin N) F) (p : Fin N) :
    GramFormula.diagonalTail (p : ℕ) b = b p p * GramFormula.diagonalTail ((p : ℕ) + 1) b := by
  rw [GramFormula.diagonalTail, GramFormula.diagonalTail, Fintype.prod_eq_mul_prod_compl p,
    Fintype.prod_eq_mul_prod_compl p, ite_eq_left le_rfl, ite_eq_right (by omega), one_mul]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' : l ≠ p := by simpa using hl
  have : (p : ℕ) ≠ l := fun h => hl' (Fin.ext h.symm)
  by_cases h : (p : ℕ) ≤ l
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem upperTriangular_mul_apply_diag {T b : Matrix (Fin N) (Fin N) F}
    (hT : T.IsUpperTriangular) (hb : b.IsUpperTriangular) (p : Fin N) :
    (T * b) p p = T p p * b p p := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hT h, zero_mul]
    · rw [hb h, mul_zero]
  · simp

/-- An invertible matrix `b κ` with `b` upper triangular and `κ` unitary has nonzero diagonal
entries of `b`. -/
theorem diag_ne_zero {g : Langlands.GeneralLinear N F} {b κ : Matrix (Fin N) (Fin N) F}
    (hg : g.val = b * κ) (hb : b.IsUpperTriangular) (p : Fin N) : b p p ≠ 0 := by
  have hdet : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  rw [hg, Matrix.det_mul, Matrix.det_of_isUpperTriangular hb] at hdet
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hdet) p (Finset.mem_univ p)

theorem gramDet_pos (g : Langlands.GeneralLinear N F) (i : ℕ) : 0 < gramDet i g.val := by
  obtain ⟨a, u, k, hk, rfl⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  have hb : ((Iwasawa.diagonalUnits a).val * u.val.val).IsUpperTriangular :=
    (Matrix.blockTriangular_diagonal _).mul u.2.1
  have hκ : k.val * star k.val = 1 := Matrix.mem_unitaryGroup_iff.mp hk
  have hg : (Iwasawa.diagonalUnits a * u.val * k : Langlands.GeneralLinear N F).val =
      ((Iwasawa.diagonalUnits a).val * u.val.val) * k.val := rfl
  rw [hg, gramDet_mul hb hκ]
  exact pow_pos (norm_pos_iff.mpr (diagonalTail_ne_zero (diag_ne_zero hg hb) i)) 2

/-- The spherical weight `φ_e = ∏_p (G_p / G_{p+1}) ^ (e_p / 2)`. -/
def sphericalWeight (e : Fin N → ℝ) (g : Langlands.GeneralLinear N F) : ℝ :=
  ∏ p : Fin N, (gramDet p g.val / gramDet ((p : ℕ) + 1) g.val) ^ (e p / 2)

/-- The value of the spherical weight on `b κ`, `b` upper triangular and `κ` unitary. -/
theorem sphericalWeight_eq (e : Fin N → ℝ) {g : Langlands.GeneralLinear N F}
    {b κ : Matrix (Fin N) (Fin N) F} (hg : g.val = b * κ) (hb : b.IsUpperTriangular)
    (hκ : κ * star κ = 1) : sphericalWeight e g = ∏ p, ‖b p p‖ ^ e p := by
  refine Finset.prod_congr rfl fun p _ => ?_
  have hne : ‖GramFormula.diagonalTail ((p : ℕ) + 1) b‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (diagonalTail_ne_zero (diag_ne_zero hg hb) _))
  rw [hg, gramDet_mul hb hκ, gramDet_mul hb hκ, diagonalTail_succ b p, norm_mul, mul_pow,
    mul_div_assoc, div_self hne, mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

theorem sphericalWeight_iwasawa (e : Fin N → ℝ) (a : Fin N → Fˣ) (u : upperUnipotent N F)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    sphericalWeight e (Iwasawa.diagonalUnits a * u.val * k) = ∏ p, ‖(a p : F)‖ ^ e p := by
  have hb : ((Iwasawa.diagonalUnits a).val * u.val.val).IsUpperTriangular :=
    (Matrix.blockTriangular_diagonal _).mul u.2.1
  rw [sphericalWeight_eq e (b := (Iwasawa.diagonalUnits a).val * u.val.val) rfl hb
    (Matrix.mem_unitaryGroup_iff.mp hk)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_mul, u.2.2 p, mul_one]

theorem sphericalWeight_pos (e : Fin N → ℝ) (g : Langlands.GeneralLinear N F) :
    0 < sphericalWeight e g :=
  Finset.prod_pos fun _ _ =>
    Real.rpow_pos_of_pos (div_pos (gramDet_pos g _) (gramDet_pos g _)) _

theorem continuous_sphericalWeight (e : Fin N → ℝ) :
    Continuous (sphericalWeight (F := F) e) := by
  refine continuous_finsetProd _ fun p _ => ?_
  have hG : ∀ i : ℕ, Continuous fun g : Langlands.GeneralLinear N F => gramDet i g.val :=
    fun i => (continuous_gramDet i).comp Units.continuous_val
  refine ((hG _).div (hG _) fun g => (gramDet_pos g _).ne').rpow_const fun g => Or.inl ?_
  exact (div_pos (gramDet_pos g _) (gramDet_pos g _)).ne'

/-- Left multiplication by an invertible upper triangular matrix `T` multiplies the spherical
weight by `∏_p ‖T_pp‖ ^ e_p`. -/
theorem sphericalWeight_upperTriangular_mul (e : Fin N → ℝ) {T : Langlands.GeneralLinear N F}
    (hT : T.val.IsUpperTriangular) (g : Langlands.GeneralLinear N F) :
    sphericalWeight e (T * g) = (∏ p, ‖T.val p p‖ ^ e p) * sphericalWeight e g := by
  obtain ⟨a, u, k, hk, rfl⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  have hb : ((Iwasawa.diagonalUnits a).val * u.val.val).IsUpperTriangular :=
    (Matrix.blockTriangular_diagonal _).mul u.2.1
  have hκ : k.val * star k.val = 1 := Matrix.mem_unitaryGroup_iff.mp hk
  have hg : (T * (Iwasawa.diagonalUnits a * u.val * k) : Langlands.GeneralLinear N F).val =
      (T.val * ((Iwasawa.diagonalUnits a).val * u.val.val)) * k.val := by
    simp only [Units.val_mul, mul_assoc]
  rw [sphericalWeight_eq e hg (hT.mul hb) hκ, sphericalWeight_eq e rfl hb hκ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [upperTriangular_mul_apply_diag hT hb, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem sphericalWeight_mul_unitary (e : Fin N → ℝ) (g : Langlands.GeneralLinear N F)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    sphericalWeight e (g * k) = sphericalWeight e g := by
  obtain ⟨a, u, k', hk', rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  rw [mul_assoc, sphericalWeight_iwasawa e a u (mul_mem hk' hk), sphericalWeight_iwasawa e a u hk']

theorem sphericalWeight_add (e f : Fin N → ℝ) (g : Langlands.GeneralLinear N F) :
    sphericalWeight (e + f) g = sphericalWeight e g * sphericalWeight f g := by
  obtain ⟨a, u, k, hk, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  rw [sphericalWeight_iwasawa _ a u hk, sphericalWeight_iwasawa _ a u hk,
    sphericalWeight_iwasawa _ a u hk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Pi.add_apply, Real.rpow_add (norm_pos_iff.mpr (a p).ne_zero)]

theorem sphericalWeight_zero (g : Langlands.GeneralLinear N F) :
    sphericalWeight (0 : Fin N → ℝ) g = 1 :=
  Finset.prod_eq_one fun p _ => by rw [Pi.zero_apply, zero_div, Real.rpow_zero]

end SphericalWeight

end Langlands.NormalizedIntertwining.Archimedean
