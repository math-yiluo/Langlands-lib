import Langlands.Covering.KazhdanPatterson.KPRankTwoPositiveCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoSpectralDuality
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryRows

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {Y X J : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
  [LocallyCompactSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [MeasurableSpace X] [Countable J] {σ : Measure X} [SFinite σ]
  {P : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace P]
  {k : Y → Lp ℂ 2 μ} {a : J → Y × X → ℂ} {κ : ℝ}

/-- Expansion of the projected diagonal by squares with a common scale. -/
def DiagonalSquareExpansion (P : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace P]
    (k : Y → Lp ℂ 2 μ) (σ : Measure X) (κ : ℝ) (a : J → Y × X → ℂ) : Prop :=
  ∀ D : Set Y, IsCompact D →
    let q := fun j z => a j z * conj (a j z) / (κ : ℂ) ^ 2
    SeriesIntegrable ((μ.restrict D).prod σ) q ∧
      continuousDiagonal P k k D = cutoffSeries (μ.restrict D) σ q

theorem DiagonalSquareExpansion.bound [MeasurableSpace J] [MeasurableSingletonClass J]
    (h : DiagonalSquareExpansion P k σ κ a) (hκ : 0 < κ) (hk : Continuous k)
    (hm : ∀ j, Measurable (a j)) (hc : ∀ j x, Continuous fun y => a j (y,x)) (y : Y) :
    squareMass (Measure.count.prod σ) (fun o : J × X => ENNReal.ofReal ‖a o.1 (y,o.2)‖) ≤
      ENNReal.ofReal κ * ENNReal.ofReal ‖k y‖ := by
  let q := fun j z => a j z * conj (a j z) / (κ : ℂ) ^ 2
  let v := Pᗮ.orthogonalProjectionOnto ∘ k
  let d := fun y => inner ℂ (v y) (v y)
  have hv := Pᗮ.orthogonalProjectionOnto.continuous.comp hk
  have hd (z) : (d z).re = ‖v z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v z)
  have hp : PositiveCutoffIdentity μ σ q d := by
    refine ⟨hv.inner (𝕜 := ℂ) hv, fun z => (hd z).symm ▸ sq_nonneg _, ?_, ?_, ?_, h⟩
    · exact fun j => ((hm j).mul (Complex.continuous_conj.measurable.comp (hm j))).div_const _
    · exact fun j x => ((hc j x).mul (Complex.continuous_conj.comp (hc j x))).div_const _
    · intro j z
      dsimp only [q]
      rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))]
  have hb := hp.pointwise y
  rw [hd, ENNReal.ofReal_pow (norm_nonneg _)] at hb
  have he (z : ℂ) : ENNReal.ofReal ‖z‖ ^ 2 = ENNReal.ofReal κ ^ 2 * ‖z * conj z / (κ : ℂ) ^ 2‖ₑ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow hκ.le, ← ENNReal.ofReal_mul (sq_nonneg _),
      norm_div, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      mul_div_cancel₀ _ (pow_ne_zero 2 hκ.ne'), ← sq, ENNReal.ofReal_pow (norm_nonneg _)]
  suffices hsq : ∀ b c : ℝ≥0∞, b ^ 2 ≤ c ^ 2 → b ≤ c by
    apply hsq
    rw [squareMass_sq, mul_pow]
    conv_lhs => simp only [he]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by finiteness))]
    exact mul_le_mul_right (hb.trans (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal
      (Pᗮ.norm_orthogonalProjectionOnto_apply_le (k y))) _)) _
  intro b c hbc
  have hroot := ENNReal.rpow_le_rpow hbc (by positivity : 0 ≤ ((2 : ℕ) : ℝ)⁻¹)
  rwa [ENNReal.pow_rpow_inv_natCast (by decide : 2 ≠ 0), ENNReal.pow_rpow_inv_natCast (by decide : 2 ≠ 0)] at hroot

end Langlands.KazhdanPatterson.RankTwoMoments
