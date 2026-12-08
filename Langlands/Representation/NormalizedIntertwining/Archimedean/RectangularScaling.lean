import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.RCLike.Lemmas

/-! # Haar measure on rectangular matrices over `ℝ` and `ℂ` under `X ↦ u X a` -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {F : Type} [RCLike F]

/-- Multiplication by a unit of `F` scales Haar measure on `F` by the normalized absolute value:
`|N_{F/ℝ}(z)| = ‖z‖^{[F : ℝ]}`. -/
theorem abs_algebraNorm_real (z : F) : |Algebra.norm ℝ z| = ‖z‖ ^ Module.finrank ℝ F := by
  have hpos : 0 < Module.finrank ℝ F := Module.finrank_pos
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_pow hpos.ne']
  -- isometric part
  have hiso : ∀ u : F, ‖u‖ = 1 → |Algebra.norm ℝ u| = 1 := by
    intro u hu
    let μ : Measure F := Measure.addHaar
    let L : F →ₗ[ℝ] F := Algebra.lmul ℝ F u
    have hL : ∀ x, L x = u * x := fun x => rfl
    have himg : L '' Metric.ball 0 1 = Metric.ball 0 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [hL, norm_mul, hu] using hx
      · intro hy
        have hu0 : u ≠ 0 := by
          intro h
          simp [h] at hu
        refine ⟨u⁻¹ * y, ?_, ?_⟩
        · simpa [norm_mul, norm_inv, hu] using hy
        · simp [hL, ← mul_assoc, mul_inv_cancel₀ hu0]
    have h := addHaar_image_linearMap μ L (Metric.ball 0 1)
    rw [himg] at h
    have hb0 : μ (Metric.ball (0 : F) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
    have hbt : μ (Metric.ball (0 : F) 1) ≠ ∞ := measure_ball_lt_top.ne
    have h1 : ENNReal.ofReal |LinearMap.det L| = 1 := by
      have := (ENNReal.mul_eq_right hb0 hbt).1 h.symm
      exact this
    have hdet : LinearMap.det L = Algebra.norm ℝ u := (Algebra.norm_apply ℝ u).symm
    rw [← hdet]
    have := ENNReal.ofReal_eq_one.1 h1
    exact this
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hdecomp : z = algebraMap ℝ F ‖z‖ * ((‖z‖⁻¹ : ℝ) • z) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      mul_inv_cancel₀ hnz, one_smul]
  have hu : ‖((‖z‖⁻¹ : ℝ) • z)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnz]
  conv_lhs => rw [hdecomp]
  rw [map_mul, Algebra.norm_algebraMap, abs_mul, hiso _ hu, mul_one, abs_pow, abs_norm]


/-- The real-linear map `X ↦ u X a` on `α × ν` arrays over `F`. -/
def mulMulReal {α ν : Type*} [Fintype α] [Fintype ν] (u : Matrix α α F) (a : Matrix ν ν F) :
    (α → ν → F) →ₗ[ℝ] (α → ν → F) where
  toFun X := u * Matrix.of X * a
  map_add' X Y := by
    change u * (Matrix.of X + Matrix.of Y) * a = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c X := by
    change u * (c • Matrix.of X) * a = c • (u * Matrix.of X * a)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem det_mulMulReal {α ν : Type*} [Fintype α] [DecidableEq α] [Fintype ν] [DecidableEq ν]
    (u : Matrix α α F) (a : Matrix ν ν F) :
    LinearMap.det (mulMulReal u a) =
      Algebra.norm ℝ u.det ^ Fintype.card ν * Algebra.norm ℝ a.det ^ Fintype.card α :=
  Langlands.HarmonicAnalysis.det_restrictScalars_mul_mul (F := ℝ) u a
    (mulMulReal u a : Matrix α ν F →ₗ[ℝ] Matrix α ν F) fun _ => rfl

/-- **Scaling of Haar measure under `X ↦ u X a`.** For invertible `u`, `a` over `F = ℝ` or `ℂ`,
pushing an additive Haar measure on `α × ν` arrays forward along `X ↦ u X a` divides it by
`|det u|_F^{|ν|} |det a|_F^{|α|}`, where `|x|_F = ‖x‖^{[F : ℝ]}`. -/
theorem map_mulMulReal_addHaar {α ν : Type*} [Fintype α] [DecidableEq α] [Fintype ν]
    [DecidableEq ν] [MeasurableSpace (α → ν → F)] [BorelSpace (α → ν → F)]
    (μ : Measure (α → ν → F)) [μ.IsAddHaarMeasure] (u : Matrix α α F) (a : Matrix ν ν F)
    (hu : u.det ≠ 0) (ha : a.det ≠ 0) :
    μ.map (mulMulReal u a) =
      ENNReal.ofReal ((‖u.det‖ ^ Module.finrank ℝ F) ^ Fintype.card ν *
        (‖a.det‖ ^ Module.finrank ℝ F) ^ Fintype.card α)⁻¹ • μ := by
  have hdet := det_mulMulReal u a
  have hnu : Algebra.norm ℝ u.det ≠ 0 := by
    intro h
    have := abs_algebraNorm_real u.det
    rw [h, abs_zero] at this
    exact (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)) this.symm
  have hna : Algebra.norm ℝ a.det ≠ 0 := by
    intro h
    have := abs_algebraNorm_real a.det
    rw [h, abs_zero] at this
    exact (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) this.symm
  have hne : LinearMap.det (mulMulReal u a) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ hnu) (pow_ne_zero _ hna)
  rw [map_linearMap_addHaar_eq_smul_addHaar μ hne, hdet, abs_inv, abs_mul, abs_pow, abs_pow,
    abs_algebraNorm_real, abs_algebraNorm_real]

end Langlands.NormalizedIntertwining.Archimedean
