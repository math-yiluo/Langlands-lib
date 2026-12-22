import Langlands.Endoscopy.EllipticSL2.TraceChart
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The invariant plane measure for a real elliptic orbit -/

noncomputable section

open scoped MatrixGroups NNReal CompactlySupported
open MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.EllipticSL2.RealPlane

variable {d : ℝ}

/-- For the conjugate of the trace-zero generator with first row `(A,Y)`, use
`(A, log Y)` as real coordinates. -/
def coord (d : ℝ) (g : SL(2, ℝ)) : ℝ × ℝ :=
  ((generatorRow d g).1, Real.log (generatorRow d g).2)

theorem height_pos (hd : d < 0) (g : SL(2, ℝ)) : 0 < (generatorRow d g).2 := by
  let : Fact (¬ IsSquare d) := ⟨not_isSquare_of_neg hd⟩
  exact lt_of_le_of_ne (sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg _)).trans (sq_nonneg _)))
    (generatorRow_ne_zero d g).symm

theorem coord_continuous (hd : d < 0) : Continuous (coord d) :=
  (generatorRow_continuous d).fst.prodMk
    ((generatorRow_continuous d).snd.log fun g => (height_pos hd g).ne')

theorem coord_proper (hd : d < 0) : IsProperMap (coord d) := by
  let : Fact (¬ IsSquare d) := ⟨not_isSquare_of_neg hd⟩
  let h := fun p : ℝ × ℝ => (Real.exp p.2, (p.1 ^ 2 - d) / Real.exp p.2)
  refine isProperMap_of_comp_of_t2 (g := h) (coord_continuous hd)
    (by unfold h; fun_prop (disch := intro; exact (Real.exp_pos _).ne')) ?_
  have he : h ∘ coord d = Prod.map (normForm d) (normForm d) ∘ columns (1 : ℝˣ) := by
    funext g
    have hdet := g.property
    rw [Matrix.det_fin_two] at hdet
    simp only [Function.comp_apply, h, coord, Real.exp_log (height_pos hd g),
      Prod.map_apply, columns, Units.val_one, one_mul]
    refine Prod.ext rfl ((div_eq_iff (height_pos hd g).ne').mpr ?_)
    simp only [generatorRow, normForm]
    linear_combination d * (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 + 1) * hdet
  rw [he]
  exact (normForm_proper.prodMap normForm_proper).comp (columns_proper _)

/-- Right multiplication by this diagonal element adds `t` to the logarithmic height. -/
def shift (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (-(t/2)), 0; 0, Real.exp (t/2)], by
    simp [Matrix.det_fin_two, ← Real.exp_add]⟩

theorem coord_shift (hd : d < 0) (g : SL(2, ℝ)) (t : ℝ) :
    coord d (g * shift t) = (0,t) + coord d g := by
  have hh : generatorRow d (g * shift t) =
      ((generatorRow d g).1, Real.exp t * (generatorRow d g).2) := by
    have he : Real.exp (t/2) * Real.exp (-(t/2)) = 1 := by rw [← Real.exp_add]; simp
    have hs : Real.exp (t/2) ^ 2 = Real.exp t := by
      rw [sq, ← Real.exp_add, add_halves]
    simp only [generatorRow, normForm, Matrix.SpecialLinearGroup.coe_mul]
    simp [shift, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · linear_combination (g.val 1 1 * g.val 1 0 - d * g.val 0 1 * g.val 0 0) * he
    · rw [mul_pow, mul_pow, hs]; ring
  simp [coord, hh, Real.log_mul (Real.exp_pos _).ne' (height_pos hd g).ne']

private theorem add_coord_proper (hd : d < 0) (u : ℝ × ℝ) :
    IsProperMap (fun g => u + coord d g) :=
  (Homeomorph.addLeft u).isProperMap.comp (coord_proper hd)

private theorem add_support (hd : d < 0) (f : C_c(ℝ × ℝ, ℝ)) (u : ℝ × ℝ) :
    HasCompactSupport (fun g => (f (u + coord d g) : ℂ)) := by
  apply HasCompactSupport.intro ((add_coord_proper hd u).isCompact_preimage f.hasCompactSupport)
  intro g hg
  exact_mod_cast image_eq_zero_of_notMem_tsupport (f := f) (x := u + coord d g) hg

private theorem plane_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs (IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))

attribute [local instance] plane_haar

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]

attribute [local instance] sl2_rightInvariant

theorem integral_translate (hd : d < 0) (f : C_c(ℝ × ℝ, ℝ)) (a t : ℝ) :
    (∫ g, f ((a,t) + coord d g) ∂μ) = ∫ g, f (coord d g) ∂μ := by
  let : Fact (¬ IsSquare d) := ⟨not_isSquare_of_neg hd⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  calc
    _ = ∫ g, (f ((0,t) + coord d g) : ℂ) ∂μ := by
      apply integral_eq_of_lowerUnipotent_average_eq μ (volume : Measure ℝ)
        ((generatorRow_continuous d).fst.div (generatorRow_continuous d).snd
          (generatorRow_ne_zero d)) (generatorRow_ratio d)
        (Complex.continuous_ofReal.comp (f.continuous.comp (add_coord_proper hd _).continuous))
        (add_support hd f _) (Complex.continuous_ofReal.comp
          (f.continuous.comp (add_coord_proper hd _).continuous)) (add_support hd f _)
      intro g
      let H := fun s => (f ((0,t) + coord d (g * lowerUnipotent s)) : ℂ)
      refine Eq.trans ?_ (integral_add_left_eq_self (μ := volume) H (a / (generatorRow d g).2))
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun s => ?_
      simp [H, coord, generatorRow_unipotent, add_mul, div_mul_cancel₀ _ (generatorRow_ne_zero d g),
        add_left_comm, add_comm]
    _ = _ := by
      simpa only [coord_shift hd] using integral_mul_right_eq_self (μ := μ)
        (fun g => (f (coord d g) : ℂ)) (shift t)

private theorem push_finite {p : SL(2, ℝ) → ℝ × ℝ} (hp : IsProperMap p) :
    IsFiniteMeasureOnCompacts (μ.map p) where
  lt_top_of_isCompact := by
    intro K hK
    rw [Measure.map_apply hp.continuous.measurable hK.measurableSet]
    exact (hp.isCompact_preimage hK).measure_lt_top

theorem push_haar (hd : d < 0) : (μ.map (coord d)).IsAddHaarMeasure := by
  have hm := (coord_continuous hd).measurable
  have : IsFiniteMeasureOnCompacts (μ.map (coord d)) := push_finite μ (coord_proper hd)
  have : IsAddLeftInvariant (μ.map (coord d)) := by
    constructor
    rintro ⟨a,t⟩
    have ht : Measurable (fun p : ℝ × ℝ => (a,t) + p) := by fun_prop
    rw [Measure.map_map ht hm]
    have : IsFiniteMeasureOnCompacts (μ.map ((fun p => (a,t) + p) ∘ coord d)) :=
      push_finite μ (add_coord_proper hd _)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf : Continuous (fun x => f x) := f.continuous
    rw [integral_map (ht.comp hm).aemeasurable hf.aestronglyMeasurable,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact integral_translate μ hd f a t
  have : NeZero (μ.map (coord d)) := by
    constructor
    intro h
    have hu := congrArg (fun ν : Measure (ℝ × ℝ) => ν Set.univ) h
    simp [Measure.map_apply hm] at hu
    exact (NeZero.ne μ) hu
  constructor

/-- The Haar normalization of the plane coordinates, relative to Lebesgue measure. -/
def scale (hd : d < 0) : ℝ≥0 := by
  have := push_haar μ hd
  exact addHaarScalarFactor (μ.map (coord d)) (volume : Measure (ℝ × ℝ))

theorem scale_pos (hd : d < 0) : 0 < scale μ hd := by
  have := push_haar μ hd
  exact addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem map_coord (hd : d < 0) : μ.map (coord d) = scale μ hd • volume := by
  have := push_haar μ hd
  exact isAddLeftInvariant_eq_smul _ _

theorem integrable_coord_iff (hd : d < 0) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Integrable (f ∘ coord d) μ ↔ Integrable f := by
  rw [← integrable_map_measure hf.aestronglyMeasurable
    (coord_continuous hd).measurable.aemeasurable, map_coord μ hd]
  exact integrable_smul_measure (ENNReal.coe_ne_zero.mpr (scale_pos μ hd).ne') ENNReal.coe_ne_top

theorem integral_coord (hd : d < 0) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    (∫ g, f (coord d g) ∂μ) = (scale μ hd : ℝ) • ∫ p, f p := by
  rw [← integral_map (coord_continuous hd).measurable.aemeasurable hf.aestronglyMeasurable,
    map_coord μ hd, integral_smul_nnreal_measure]
  rfl

end Langlands.Endoscopy.EllipticSL2.RealPlane
