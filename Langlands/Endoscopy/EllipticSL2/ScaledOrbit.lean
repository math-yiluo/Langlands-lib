import Langlands.Endoscopy.EllipticSL2.TraceChart
import Langlands.Endoscopy.EllipticSL2.ChartReduction
import Langlands.HarmonicAnalysis.RectangularFourierCovarianceProof

/-! # Rescaled elliptic orbital integrals on the upper-right chart -/

noncomputable section

open scoped MatrixGroups Topology NNReal
open MeasureTheory Langlands.HarmonicAnalysis Filter

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F] [ProperSpace F] {v : AbsoluteValue F ℝ}

section Additive

variable [MeasurableSpace F] [BorelSpace F] (ds : Measure F) [ds.IsAddHaarMeasure]

theorem integral_affine_scale (hv : ∀ u : Fˣ, ((distribHaarChar F u : ℝ≥0) : ℝ) = v u)
    (h : F → ℂ) (a b : F) (hb : b ≠ 0) :
    (v b : ℂ) * (∫ s, h (a + b * s) ∂ds) = ∫ s, h s ∂ds := by
  let u := Units.mk0 b hb
  have he : MeasurableEmbedding (fun s : F => (u : F) * s) :=
    (Homeomorph.smul u).measurableEmbedding
  have hm := he.integral_map (μ := ds) (fun s => h (a + s))
  rw [map_mul_left_eq_inv_distribHaarChar, integral_smul_nnreal_measure,
    integral_add_left_eq_self] at hm
  change (v (u : F) : ℂ) * (∫ s, h (a + (u : F) * s) ∂ds) = _
  rw [← hm, ← hv, ← Complex.real_smul, ← NNReal.smul_def,
    smul_inv_smul₀ distribHaarChar_pos.ne']

end Additive

variable {d : F} (v) (f : SL(2, F) → ℂ) (i : Fˣ) {w : Torus d}

/-- Integrand with orbit parameter `i/b` and the scalar `v b`, where `w = a + bη`. -/
def scaledIntegrand (hw : w.val.val.im ≠ 0) (x : SL(2, F)) : ℂ :=
  (v w.val.val.im : ℂ) * f (dilate (i / Units.mk0 w.val.val.im hw) (x⁻¹ * embed d w * x))

omit [ProperSpace F] in
theorem scaledIntegrand_continuous (hw : w.val.val.im ≠ 0) (hf : Continuous f) :
    Continuous (scaledIntegrand v f i hw) := by
  exact continuous_const.mul (hf.comp ((dilate_continuous _).comp (by fun_prop)))

variable [Fact (¬ IsSquare d)]

theorem scaledIntegrand_compact (hw : w.val.val.im ≠ 0) (hc : HasCompactSupport f) :
    HasCompactSupport (scaledIntegrand v f i hw) := by
  have hk := hc.comp_homeomorph (dilateEquiv (i / Units.mk0 w.val.val.im hw)).toHomeomorph
  apply HasCompactSupport.intro ((orbitRep_proper hw 1 false).isCompact_preimage hk)
  intro x hx
  change (x⁻¹ * embed d w * x) ∉ tsupport (f ∘ dilate (i / Units.mk0 w.val.val.im hw)) at hx
  have he := image_eq_zero_of_notMem_tsupport hx
  exact mul_eq_zero_of_right _ he

variable {v f i}

omit [ProperSpace F] [Fact (¬ IsSquare d)] in
theorem scaledIntegrand_chart {τ : F} (hw : w.val.val.im ≠ 0)
    (ht : ∀ δ : SL(2, F), δ.val.trace = (embed d w).val.trace →
      f δ = f (upperChart τ (δ.val 0 0) (δ.val 0 1))) (x : SL(2, F)) (s : F) :
    scaledIntegrand v f i hw (x * lowerUnipotent s) = (v w.val.val.im : ℂ) *
      f (upperChart τ (w.val.val.re + w.val.val.im * (generatorRow d x).1 +
        w.val.val.im * (generatorRow d x).2 * s) ((i : F) * (generatorRow d x).2)) := by
  let g := x * lowerUnipotent s
  let u := i / Units.mk0 w.val.val.im hw
  have htr : (dilate u (g⁻¹ * embed d w * g)).val.trace = (embed d w).val.trace := by
    rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
    exact orbitRep_trace w u true
  have he := embed_conjugate_row w (x * lowerUnipotent s)
  rw [generatorRow_unipotent] at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  rw [scaledIntegrand, ht _ htr]
  change _ * f (upperChart τ ((g⁻¹ * embed d w * g).val 0 0)
    ((u : F) * (g⁻¹ * embed d w * g).val 0 1)) = _
  dsimp only [g,u]
  rw [h₁,h₂,Units.val_div_eq_div_val, Units.val_mk0, ← mul_assoc, div_mul_cancel₀ _ hw]
  ring_nf

theorem scaledIntegrand_average [MeasurableSpace F] [BorelSpace F] (ds : Measure F)
    [ds.IsAddHaarMeasure] (hv : ∀ u : Fˣ, ((distribHaarChar F u : ℝ≥0) : ℝ) = v u)
    {τ : F} (hw : w.val.val.im ≠ 0)
    (ht : ∀ δ : SL(2, F), δ.val.trace = (embed d w).val.trace →
      f δ = f (upperChart τ (δ.val 0 0) (δ.val 0 1))) (i : Fˣ) (x : SL(2, F)) :
    (v (generatorRow d x).2 : ℂ) *
        (∫ s, scaledIntegrand v f i hw (x * lowerUnipotent s) ∂ds) =
      ∫ A, f (upperChart τ A ((i : F) * (generatorRow d x).2)) ∂ds := by
  simp_rw [scaledIntegrand_chart hw ht]
  rw [integral_const_mul, ← mul_assoc, mul_comm (v _ : ℂ), ← Complex.ofReal_mul, ← map_mul]
  exact integral_affine_scale ds hv (fun A => f (upperChart τ A _)) _ _
    (mul_ne_zero hw (generatorRow_ne_zero d x))

variable [CharZero F] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]

omit [Fact (¬ IsSquare d)] in
theorem integral_scaledIntegrand (v : AbsoluteValue F ℝ) (f : SL(2, F) → ℂ)
    (i : Fˣ) (hw : w.val.val.im ≠ 0) :
    (∫ x, scaledIntegrand v f i hw x ∂μ) =
      (v w.val.val.im : ℂ) * groupOrbit μ f (scaled w (i / Units.mk0 w.val.val.im hw)) := by
  unfold scaledIntegrand
  rw [integral_const_mul, ← show dilate (i / Units.mk0 w.val.val.im hw) (embed d w) =
    scaled w (i / Units.mk0 w.val.val.im hw) from rfl, ← groupOrbit_dilate]
  rfl

theorem scaledOrbit_eq (hv : ∀ u : Fˣ, ((distribHaarChar F u : ℝ≥0) : ℝ) = v u)
    (hf : Continuous f) (hc : HasCompactSupport f) {τ : F} {z : Torus d}
    (hw : w.val.val.im ≠ 0) (hz : z.val.val.im ≠ 0)
    (ht : ∀ δ : SL(2, F), δ.val.trace = (embed d w).val.trace →
      f δ = f (upperChart τ (δ.val 0 0) (δ.val 0 1)))
    (ht' : ∀ δ : SL(2, F), δ.val.trace = (embed d z).val.trace →
      f δ = f (upperChart τ (δ.val 0 0) (δ.val 0 1))) (i : Fˣ) :
    (v w.val.val.im : ℂ) * groupOrbit μ f (scaled w (i / Units.mk0 w.val.val.im hw)) =
      (v z.val.val.im : ℂ) * groupOrbit μ f (scaled z (i / Units.mk0 z.val.val.im hz)) := by
  let := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := sl2_rightInvariant μ
  have hr : Continuous (fun x => (generatorRow d x).1 / (generatorRow d x).2) :=
    (generatorRow_continuous d).fst.div (generatorRow_continuous d).snd (generatorRow_ne_zero d)
  rw [← integral_scaledIntegrand, ← integral_scaledIntegrand]
  apply integral_eq_of_lowerUnipotent_average_eq μ Measure.addHaar hr (generatorRow_ratio d)
    (scaledIntegrand_continuous v f i hw hf) (scaledIntegrand_compact v f i hw hc)
    (scaledIntegrand_continuous v f i hz hf) (scaledIntegrand_compact v f i hz hc)
  intro x
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (v.pos (generatorRow_ne_zero d x)).ne')
  rw [scaledIntegrand_average _ hv hw ht, scaledIntegrand_average _ hv hz ht']

end Langlands.Endoscopy.EllipticSL2
