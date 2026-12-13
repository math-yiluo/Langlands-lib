import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationConstruction
import Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet

/-! # Common parameter shifts of the rank-two complex Jacquet integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPComplexOpenCell

open Matrix _root_.MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.ComplexDuality Langlands.GeneralLinear
open scoped ContDiff

local notation "Coordinates" => InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) → ℂ

private theorem det_jacquetPoint_rankTwo (x : Coordinates) :
    (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
  have h00 : (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    rw [jacquetPoint_entry, show (Fin.rev (0 : Fin 2)) = 1 from rfl]
    norm_num [unipotentEntry]
  have h01 : (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by
    rw [jacquetPoint_entry, show (Fin.rev (0 : Fin 2)) = 1 from rfl, unipotentEntry_self]
  have h10 : (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    rw [jacquetPoint_entry, show (Fin.rev (1 : Fin 2)) = 0 from rfl, unipotentEntry_self]
  simp [Matrix.det_fin_two, h00, h01, h10]

private theorem gramRatio_mul_jacquetPoint_rankTwo (x : Coordinates) :
    gramRatio 0 (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) *
      gramRatio 1 (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  let y := (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ)
  let e : {j : Fin 2 // 0 ≤ (j : ℕ)} ≃ Fin 2 := Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _
  have hrows : tailRows 0 y * (tailRows 0 y)ᴴ = (y * yᴴ).submatrix e e := by
    ext i j
    rfl
  have h0 : gramMinor 0 y = 1 := by
    rw [gramMinor, tailGram, hrows, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
      Matrix.det_conjTranspose, det_jacquetPoint_rankTwo]
    simp
  have h2 : gramMinor 2 y = 1 := by
    let : IsEmpty {j : Fin 2 // 2 ≤ (j : ℕ)} := ⟨fun j => (Nat.not_le_of_lt j.val.isLt) j.2⟩
    rw [gramMinor, tailGram, Matrix.det_isEmpty]
    exact Complex.one_re
  change gramRatio 0 y * gramRatio 1 y = 1
  simp only [gramRatio, h0, h2, one_div, div_one]
  exact inv_mul_cancel₀ (ComplexDuality.gramMinor_pos 1 (jacquetPoint x)).ne'

private theorem covariantFactor_jacquetPoint_add_const (k : Fin 2 → ℤ)
    (s : Fin 2 → ℂ) (z : ℂ) (x : Coordinates) :
    covariantFactor k (fun i => s i + z) (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) =
      covariantFactor k s (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ) := by
  let y := (jacquetPoint x : Matrix (Fin 2) (Fin 2) ℂ)
  have hpos (i : ℕ) : 0 < gramRatio i y := gramRatio_pos i (jacquetPoint x)
  have hpow : ∏ i : Fin 2, ((gramRatio i y : ℝ) : ℂ) ^ z = 1 := by
    rw [Fin.prod_univ_two]
    change ((gramRatio 0 y : ℝ) : ℂ) ^ z * ((gramRatio 1 y : ℝ) : ℂ) ^ z = 1
    have hprod : gramRatio 0 y * gramRatio 1 y = 1 := gramRatio_mul_jacquetPoint_rankTwo x
    rw [← Complex.mul_cpow_ofReal_nonneg (hpos 0).le (hpos 1).le, ← Complex.ofReal_mul, hprod]
    simp
  have hshift (i : Fin 2) :
      ((gramRatio i y : ℝ) : ℂ) ^ (s i + z + rhoShift 2 i) =
        ((gramRatio i y : ℝ) : ℂ) ^ (s i + rhoShift 2 i) * ((gramRatio i y : ℝ) : ℂ) ^ z := by
    rw [add_right_comm (s i) z, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hpos i).ne')]
  change covariantFactor k (fun i => s i + z) y = covariantFactor k s y
  simp_rw [covariantFactor, hshift, ← mul_assoc, Finset.prod_mul_distrib, hpow, mul_one]

/-- In rank two the open-cell Jacquet integral is invariant under a common shift of the
two principal-series parameters. The determinant along its integration locus is `-1`. -/
theorem jacquetIntegral_openCellSection_add_const (k : Fin 2 → ℤ) (ε : Fin 2 → ℝ)
    (φ : Coordinates → ℝ) (s : Fin 2 → ℂ) (z : ℂ) :
    kpComplexCoordinateJacquetIntegral (openCellSection k ε φ (fun i => s i + z)) =
      kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s) := by
  unfold kpComplexCoordinateJacquetIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [jacquetIntegrand_openCellSection, jacquetWeight, covariantFactor_jacquetPoint_add_const]

/-- For an open-cell family with an entire coordinate integral, an entire continuation of
the Jacquet functional evaluates to the coordinate integral at every parameter. -/
theorem entireJacquetContinuation_apply_openCellSection {r : ℕ} {k : Fin r → ℤ}
    {Λ : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
    (hΛ : IsKPComplexEntireJacquetContinuation k Λ) {ε : Fin r → ℝ}
    (hε : ∀ i, 0 < ε i) {φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hJ : Differentiable ℂ (fun s => kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s)))
    (s : Fin r → ℂ) :
    Λ s (openCellSection k ε φ s) = kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s) := by
  obtain ⟨hhol, heq⟩ := hΛ _ (isKPComplexFlatFamily_openCellSection k hε hφ)
  exact congrFun (eq_of_differentiable_of_eqOn_dominant hhol hJ heq) s

end Langlands.KazhdanPatterson.KPComplexOpenCell

namespace Langlands.KazhdanPatterson

/-- The archimedean normalizing factor depends only on parameter differences. -/
theorem kpComplexNormalizedWhittakerFactor_add_const (n r : ℕ) (k : Fin r → ℤ)
    (s : Fin r → ℂ) (z : ℂ) :
    kpComplexNormalizedWhittakerFactor n k (fun i => s i + z) =
      kpComplexNormalizedWhittakerFactor n k s := by
  simp only [kpComplexNormalizedWhittakerFactor, kpComplexMetaplecticGammaFactor,
    kpComplexMetaplecticLProduct, add_sub_add_right_eq_sub]

end Langlands.KazhdanPatterson
