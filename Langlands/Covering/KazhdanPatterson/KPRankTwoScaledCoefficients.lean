import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalInterchange
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {I J X Y E : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [Countable J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure Y} [IsFiniteMeasure μ] {ν : Measure X} [SFinite ν]

/-- Mixed coefficient product after removing the two copies of the real scale. -/
def scaledCoefficientPair (κ : ℝ) (C : I → J → Y × X → ℂ) (f g : I) (j : J) (z : Y × X) : ℂ :=
  C f j z * conj (C g j z) / (κ : ℂ) ^ 2

/-- Integrate a mixed row pairing by any countable Hilbert basis whose scaled
coefficients have jointly measurable representatives. Only the two diagonal
masses need an integrable density on the base. -/
theorem cutoff_of_scaledCoefficients (b : HilbertBasis J ℂ E) {κ : ℝ} (hk : 0 < κ)
    (R : I → Y → Lp E 2 ν) (C : I → J → Y × X → ℂ) (a : I → I → Y → ℂ)
    (hm : ∀ f j, Measurable (C f j))
    (hc : ∀ f y j, ∀ᵐ x ∂ν, (κ : ℂ) * inner ℂ (R f y x) (b j) = C f j (y,x))
    (ha : ∀ f, Integrable (a f f) μ)
    (he : ∀ f g T, MeasurableSet T → (∫ y in T, a f g y ∂μ) =
      ∫ y in T, ∫ x, inner ℂ (R f y x) (R g y x) ∂ν ∂μ) (f g : I) :
    let q := scaledCoefficientPair κ C f g
    (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂μ.prod ν) < ⊤ ∧ (∀ j, Integrable (q j) (μ.prod ν)) ∧
      (∫ y, a f g y ∂μ) = cutoffSeries μ ν q := by
  let q := scaledCoefficientPair κ C
  have hm' (u w : I) (j : J) : Measurable (q u w j) :=
    ((hm u j).mul (Complex.continuous_conj.measurable.comp (hm w j))).div_const _
  have hp (u w : I) (y : Y) : ∀ᵐ x ∂ν,
      HasSum (fun j => q u w j (y,x)) (inner ℂ (R u y x) (R w y x)) := by
    filter_upwards [ae_all_iff.mpr (hc u y), ae_all_iff.mpr (hc w y)] with x hx hy
    refine (b.hasSum_inner_mul_inner (R u y x) (R w y x)).congr_fun fun j => ?_
    dsimp only [q, scaledCoefficientPair]
    rw [← hx, ← hy, map_mul, Complex.conj_ofReal, inner_conj_symm]
    have hn : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp
  have hi (u w : I) (y : Y) : (fun x => ∑' j, q u w j (y,x)) =ᵐ[ν]
      fun x => inner ℂ (R u y x) (R w y x) := (hp u w y).mono fun _ h => h.tsum_eq
  have hd (u : I) : DiagonalControl μ ν (q u u) := by
    refine ⟨hm' u u, ?_, fun y => (hp u u y).mono fun _ h => h.summable,
      fun y => (L2.integrable_inner (𝕜 := ℂ) (R u y) (R u y)).congr (hi u u y).symm,
      a u u, ha u, fun T hT => ?_⟩
    · intro j z
      dsimp only [q, scaledCoefficientPair]
      rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))]
    · rw [he u u T hT]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => integral_congr_ae (hi u u y))
  have h := diagonal_interchange (hd f) (hd g) (hm' f g) (by
    intro j z
    simp only [q, scaledCoefficientPair, norm_div, norm_mul, Complex.norm_conj, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖C f j z‖ - ‖C g j z‖)]) (norm_nonneg _))
  refine ⟨h.1,h.2.1,?_⟩
  have hfg := he f g univ MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hfg
  exact hfg.trans ((integral_congr_ae (Filter.Eventually.of_forall fun y =>
    integral_congr_ae (hi f g y).symm)).trans h.2.2)

end Langlands.KazhdanPatterson.RankTwoMoments
