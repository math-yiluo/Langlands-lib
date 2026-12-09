import Langlands.Covering.CentralCoverRightConvolutionDifferentiation

/-! # Uniform growth of covering convolution eigenfunctions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "height" => adelicHeight F G rho
local notation "sourceNorm" => adelicSourceNorm F G rho

include hN in
private theorem coverRightConvolution_bound_of_height {f k : E → ℂ}
    (hk : Continuous k) (hkc : HasCompactSupport k) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * height (π x) ^ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖coverRightConvolution hπ k f x‖ ≤ B * sourceNorm (π x) ^ R := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let measure := coverHaarMeasure hπ
  let scale : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hscale : 0 < scale := pow_pos (by exact_mod_cast hN) _
  have hH (g : AdelicGroupPoints F G) : 0 < height g :=
    zero_lt_one.trans_le (one_le_adelicHeight F G rho hN g)
  let w (a : E) := ‖k a‖ * height (π a) ^ R
  have hwc : Continuous w := hk.norm.mul
    (((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous).rpow_const
      fun a => Or.inl (hH _).ne')
  have hw : Integrable w measure := hwc.integrable_of_hasCompactSupport hkc.norm.mul_right
  have hw₀ (a : E) : 0 ≤ w a := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hH _).le _)
  refine ⟨C * (∫ a, w a ∂measure) * scale ^ R,
    mul_nonneg (mul_nonneg hC (integral_nonneg hw₀)) (Real.rpow_nonneg hscale.le _), fun x => ?_⟩
  have hdom (a : E) : ‖k a * f (x * a)‖ ≤ (C * height (π x) ^ R) * w a := by
    rw [norm_mul]
    have hmul : height (π (x * a)) ≤ height (π x) * height (π a) := by
      rw [map_mul]
      exact adelicHeight_mul_le F G rho hN _ _
    have hpow := Real.rpow_le_rpow (hH _).le hmul hR
    rw [Real.mul_rpow (hH _).le (hH _).le] at hpow
    calc
      _ ≤ ‖k a‖ * (C * height (π (x * a)) ^ R) :=
        mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
      _ ≤ ‖k a‖ * (C * (height (π x) ^ R * height (π a) ^ R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) (norm_nonneg _)
      _ = _ := by unfold w; ring
  calc
    _ ≤ ∫ a, (C * height (π x) ^ R) * w a ∂measure :=
      norm_integral_le_of_norm_le (hw.const_mul _) (Eventually.of_forall hdom)
    _ = _ := by
      rw [integral_const_mul,
        show height (π x) = scale * sourceNorm (π x) from adelicHeight_eq_scalar_mul_sourceNorm F G rho _,
        Real.mul_rpow hscale.le (adelicSourceNorm_pos F G rho hN _).le]
      ring

/-- Every archimedean derivative of a covered convolution obeys the input's nonnegative
pointwise height exponent. -/
def CoverConvolutionUniformGrowthStatement : Prop :=
  0 < N →
  ∀ (R : ℝ), 0 ≤ R → ∀ (k f : E → ℂ), IsCoverTestFunction π k →
    LocallyIntegrable f (coverHaarMeasure hπ) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * height (π x) ^ R) →
    HasUniformGrowthExponent hsmooth hcalc rho π R (coverRightConvolution hπ k f)

theorem coverConvolutionUniformGrowth :
    CoverConvolutionUniformGrowthStatement hπ hsmooth hcalc rho := by
  intro hN R hR k f hk hloc
  rintro ⟨C, hC, hbound⟩
  obtain ⟨_, hsm, hder⟩ := coverRightConvolutionDifferentiation d hsmooth hcalc hπ hk hloc
  choose g hg using hsm.2.1
  refine ⟨g, hg, fun a => ?_⟩
  have htest := (coverConvolutionKernelDerivative_testFunction d hsmooth hcalc hπ hk a).1
  obtain ⟨B, -, hB⟩ := coverRightConvolution_bound_of_height hπ rho hN htest.1.1 htest.2.1 hR hC hbound
  exact ⟨B, fun x => by
    rw [← coverEnvelopingValue_of_slice hcalc hπ hsm a (hg x), hder a]
    exact hB x⟩

include hN in
/-- A nonzero finite convolution eigenrelation makes a continuous function with a pointwise
height bound a function of uniform growth at the same exponent. -/
theorem hasUniformGrowthExponent_of_convolutionEigenrelation
    {I : Type*} [Fintype I] (R : ℝ) (hR : 0 ≤ R) (k : I → E → ℂ)
    (hk : ∀ i, IsCoverTestFunction π (k i)) {f : E → ℂ} (hf : Continuous f)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * height (π x) ^ R)
    (b : I → ℂ) {c : ℂ} (hc : c ≠ 0)
    (heig : ∀ x, ∑ i, b i * coverRightConvolution hπ (k i) f x = c * f x) :
    HasUniformGrowthExponent hsmooth hcalc rho π R f := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  have hloc : LocallyIntegrable f (coverHaarMeasure hπ) := hf.locallyIntegrable
  have hgrowth (i : I) := coverConvolutionUniformGrowth hπ hsmooth hcalc rho hN
    R hR (k i) f (hk i) hloc hbound
  choose g hg hD using hgrowth
  have hnorm (x : E) : ∑ i, (b i / c) * coverRightConvolution hπ (k i) f x = f x := by
    calc
      _ = (∑ i, b i * coverRightConvolution hπ (k i) f x) / c := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [heig, mul_div_cancel_left₀ _ hc]
  let s (x : E) : InfinitePlotSmoothFunctions F G := ∑ i, (b i / c) • g i x
  refine ⟨s, fun x => ?_, fun a => ?_⟩
  · have hs : ∀ᶠ y in 𝓝 (1 : E), ∀ i, ∀ z : InfiniteAdelicGroupPoints F G,
        π y = ofInfinite F G z → coverRightConvolution hπ (k i) f (x * y) = (g i x).val z :=
      Filter.eventually_all.mpr fun i => hg i x
    filter_upwards [hs] with y hy z hz
    rw [← hnorm (x * y)]
    simp only [s, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hy i z hz)
  · choose m hm using fun i => hD i a
    refine ⟨∑ i, ‖b i / c‖ * m i, fun x => ?_⟩
    simp only [s, map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm i x) (norm_nonneg _))

end Langlands.Covering.CentralCover
