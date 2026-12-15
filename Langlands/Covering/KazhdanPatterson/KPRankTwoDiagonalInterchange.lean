import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {Y X J : Type*} [MeasurableSpace Y] [MeasurableSpace X] [Countable J]
  {μ : Measure Y} [IsFiniteMeasure μ] {ν : Measure X} [SFinite ν]

private theorem integrable_of_equal_integrals {u v : Y → ℂ} (hu : Measurable u) (hv : Integrable v μ)
    (he : ∀ D, MeasurableSet D → (∫ y in D, u y ∂μ) = ∫ y in D, v y ∂μ) : Integrable u μ := by
  let S := fun n : ℕ => {y | ‖u y‖ ≤ (n : ℝ)}
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_le hu.norm measurable_const
  have ha (n : ℕ) : ∀ᵐ y ∂μ, y ∈ S n → u y = v y := by
    have hi : Integrable u (μ.restrict (S n)) :=
      (integrable_const (n : ℝ)).mono' hu.aestronglyMeasurable (ae_restrict_mem (hm n))
    apply (ae_restrict_iff' (hm n)).mp
    refine Integrable.ae_eq_of_forall_setIntegral_eq u v hi hv.integrableOn ?_
    intro D hD _
    rw [Measure.restrict_restrict hD, he _ (hD.inter (hm n))]
  refine hv.congr ?_
  filter_upwards [ae_all_iff.mpr ha] with y hy
  obtain ⟨n, hn⟩ := exists_nat_ge ‖u y‖
  exact (hy n hn).symm

/-- The order of integration and summation suited to the pairing of individual terms. -/
def cutoffSeries (μ : Measure Y) (ν : Measure X) (q : J → Y × X → ℂ) : ℂ :=
  ∑' j, ∫ x, ∫ y, q j (y, x) ∂μ ∂ν

omit [Countable J] [SFinite ν] in
private theorem spectral_mass {q : J → X → ℂ} (hp : ∀ j x, (q j x).re = ‖q j x‖)
    (hs : ∀ᵐ x ∂ν, Summable (fun j => q j x)) (hi : Integrable (fun x => ∑' j, q j x) ν) :
    (∫⁻ x, ∑' j, ‖q j x‖ₑ ∂ν) = ENNReal.ofReal (∫ x, ∑' j, q j x ∂ν).re := by
  have he (x : X) (hx : Summable (fun j => q j x)) : (∑' j, q j x).re = ∑' j, ‖q j x‖ := by
    rw [Complex.re_tsum hx]
    exact tsum_congr fun j => hp j x
  have hn : 0 ≤ᵐ[ν] fun x => (∑' j, q j x).re := by
    filter_upwards [hs] with x hx
    rw [he x hx]
    exact tsum_nonneg fun j => norm_nonneg _
  have hr : (∫ x, (∑' j, q j x).re ∂ν) = (∫ x, ∑' j, q j x ∂ν).re := Complex.reCLM.integral_comp_comm hi
  rw [← hr, ofReal_integral_eq_lintegral_ofReal (f := fun x => (∑' j, q j x).re) hi.re hn]
  refine lintegral_congr_ae (hs.mono fun x hx => ?_)
  dsimp only
  rw [he x hx, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hx.norm]
  exact tsum_congr fun j => ofReal_norm _ |>.symm

private theorem diagonal_mass {q : J → Y × X → ℂ} (hm : ∀ j, Measurable (q j))
    (hp : ∀ j z, (q j z).re = ‖q j z‖)
    (hs : ∀ y, ∀ᵐ x ∂ν, Summable (fun j => q j (y, x)))
    (hi : ∀ y, Integrable (fun x => ∑' j, q j (y, x)) ν)
    {v : Y → ℂ} (hv : Integrable v μ)
    (he : ∀ D, MeasurableSet D → (∫ y in D, ∫ x, ∑' j, q j (y, x) ∂ν ∂μ) = ∫ y in D, v y ∂μ) :
    (∫⁻ z, ∑' j, ‖q j z‖ₑ ∂μ.prod ν) < ⊤ := by
  have hq : Measurable (fun z => ∑' j, q j z) := Measurable.tsum hm
  have hf := integrable_of_equal_integrals hq.stronglyMeasurable.integral_prod_right'.measurable hv he
  rw [lintegral_prod _ (Measurable.tsum fun j => (hm j).enorm).aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hf.hasFiniteIntegral
  rw [spectral_mass (q := fun j x => q j (y,x)) (fun j x => hp j (y,x)) (hs y) (hi y),
    ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)

/-- Sufficient data from the positive diagonal for absolute integrability of the mixed terms. -/
def DiagonalControl (μ : Measure Y) (ν : Measure X) (q : J → Y × X → ℂ) : Prop :=
  (∀ j, Measurable (q j)) ∧ (∀ j z, (q j z).re = ‖q j z‖) ∧
  (∀ y, ∀ᵐ x ∂ν, Summable (fun j => q j (y, x))) ∧
  (∀ y, Integrable (fun x => ∑' j, q j (y, x)) ν) ∧
  ∃ v : Y → ℂ, Integrable v μ ∧ ∀ D, MeasurableSet D → (∫ y in D, ∫ x, ∑' j, q j (y, x) ∂ν ∂μ) = ∫ y in D, v y ∂μ

private theorem DiagonalControl.mass {q : J → Y × X → ℂ} (h : DiagonalControl μ ν q) :
    (∫⁻ z, ∑' j, ‖q j z‖ₑ ∂μ.prod ν) < ⊤ := by
  obtain ⟨hm, hp, hs, hi, v, hv, he⟩ := h
  exact diagonal_mass hm hp hs hi hv he

theorem diagonal_interchange {a b q : J → Y × X → ℂ}
    (ha : DiagonalControl μ ν a) (hb : DiagonalControl μ ν b) (hm : ∀ j, Measurable (q j))
    (hle : ∀ j z, ‖q j z‖ ≤ ‖a j z‖ + ‖b j z‖) :
    (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂μ.prod ν) < ⊤ ∧ (∀ j, Integrable (q j) (μ.prod ν)) ∧
    (∫ y, ∫ x, ∑' j, q j (y,x) ∂ν ∂μ) = cutoffSeries μ ν q := by
  have hf : (∫⁻ z, ∑' j, ‖q j z‖ₑ ∂μ.prod ν) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_)
      (lt_of_eq_of_lt (lintegral_add_left (Measurable.tsum fun j => (ha.1 j).enorm) _)
        (ENNReal.add_lt_top.mpr ⟨ha.mass, hb.mass⟩))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    simp only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle j z)
  have ht := hf
  rw [lintegral_tsum (fun j => (hm j).enorm.aemeasurable)] at ht
  have hi (j : J) : Integrable (q j) (μ.prod ν) :=
    ⟨(hm j).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun i => ∫⁻ z, ‖q i z‖ₑ ∂μ.prod ν) j) ht⟩
  have hs : Integrable (fun z => ∑' j, q j z) (μ.prod ν) :=
    ⟨(Measurable.tsum hm).aestronglyMeasurable, lt_of_le_of_lt
      (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) hf⟩
  refine ⟨ht, hi, ?_⟩
  rw [← integral_prod _ hs, integral_tsum (fun j => (hi j).1) ht.ne]
  exact tsum_congr fun j => integral_prod_symm _ (hi j)

end Langlands.KazhdanPatterson.RankTwoMoments
