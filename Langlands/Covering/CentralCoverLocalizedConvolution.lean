import Langlands.Covering.CentralCoverConvolutionApproximation
import Langlands.Covering.CentralCoverCompactKernelAverage

/-! # Localized convolution approximation on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "Af" => FiniteAdelicGroupPoints F G
local notation "μ" => coverHaarMeasure hπ

/-- The kernel vanishes outside the inverse image of the specified finite adelic subgroup. -/
def HasCoverFiniteProjectionSupport (L : Subgroup Af) (h : E → ℂ) : Prop :=
  ∀ x, h x ≠ 0 → finite F G (π x) ∈ L

include hsmooth in
/-- A localized test kernel approximates a finite family by right convolution on a compact set. -/
theorem exists_coverRightConvolution_approximation_in_nhds {m : ℕ} (f : Fin m → C(E, ℂ))
    {V : Set E} (hV : V ∈ 𝓝 1) {C : Set E} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → ℂ, IsCoverTestFunction π h ∧ (∀ x, h x ≠ 0 → x ∈ V) ∧
      ∀ i x, x ∈ C → ‖coverRightConvolution hπ h (f i) x - f i x‖ ≤ ε := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let Near : Set E := {t | ∀ i, ∀ x ∈ C, ‖f i (x * t) - f i x‖ < ε}
  have hNear : Near ∈ 𝓝 1 := by
    change ∀ᶠ t in 𝓝 (1 : E), ∀ i, ∀ x ∈ C, ‖f i (x * t) - f i x‖ < ε
    rw [Filter.eventually_all]
    intro i
    apply hC.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun z : E × E => ‖f i (z.2 * z.1) - f i z.2‖) :=
      (((f i).continuous.comp (continuous_snd.mul continuous_fst)).sub
        ((f i).continuous.comp continuous_snd)).norm
    exact hc.continuousAt.eventually_lt (g := fun _ => ε) continuousAt_const (by simpa using hε)
  obtain ⟨k, hk, hsupp, hn, hm⟩ :=
    exists_normalizedCoverTestFunction hπ hsmooth (V ∩ Near) (inter_mem hV hNear)
  let h (t : E) : ℂ := k t
  have hzero (t : E) (ht : t ∉ tsupport k) : h t = 0 := by
    simp only [h, image_eq_zero_of_notMem_tsupport ht, Complex.ofReal_zero]
  have hkernel (t : E) (ht : h t ≠ 0) : t ∈ tsupport k := by
    by_contra hnmem
    exact ht (hzero t hnmem)
  refine ⟨h, hk, fun t ht => (hsupp (hkernel t ht)).1, fun i x hx => ?_⟩
  have hi : Integrable (fun t => h t * f i (x * t)) μ :=
    (hk.1.1.mul ((f i).continuous.comp (continuous_const.mul continuous_id)))
      |>.integrable_of_hasCompactSupport hk.2.1.mul_right
  have hic : Integrable (fun t => h t * f i x) μ :=
    (hk.1.1.mul continuous_const).integrable_of_hasCompactSupport hk.2.1.mul_right
  have hkc : (∫ t, h t * f i x ∂μ) = f i x := by
    rw [integral_mul_const, show h = (fun t => (k t : ℂ)) from rfl,
      integral_complex_ofReal, hm, Complex.ofReal_one, one_mul]
  calc
    _ = ‖∫ t, h t * (f i (x * t) - f i x) ∂μ‖ := by
      simp only [mul_sub, integral_sub hi hic, hkc, coverRightConvolution]
    _ ≤ ∫ t, ε * k t ∂μ := by
      have hkint : Integrable (Complex.re ∘ h) μ :=
        (Complex.continuous_re.comp hk.1.1).integrable_of_hasCompactSupport
          (hk.2.1.comp_left Complex.zero_re)
      have hdom : Integrable (fun t => ε * k t) μ := by
        simpa only [Function.comp_apply, h, Complex.ofReal_re] using hkint.const_mul ε
      apply norm_integral_le_of_norm_le hdom
      exact Eventually.of_forall fun t => by
        by_cases ht : t ∈ tsupport k
        · simp only [norm_mul, h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn t),
            mul_comm ε]
          exact mul_le_mul_of_nonneg_left ((hsupp ht).2 i x hx).le (hn t)
        · simp only [hzero t ht, zero_mul, norm_zero, image_eq_zero_of_notMem_tsupport ht,
            mul_zero, le_refl]
    _ = ε := by rw [integral_const_mul, hm, mul_one]

section CompactAverages

variable (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (measure : Measure B) [IsFiniteMeasure measure]

/-- Compact averages with weights reproducing the input family approximate the family
on compact sets, with the original kernel supported over a prescribed open finite level. -/
def CoverLocalizedAveragedConvolutionStatement : Prop :=
  have := hcalc
  have := ‹CompactSpace B›
  have := ‹BorelSpace B›
  have := ‹IsFiniteMeasure measure›
  ∀ {m : ℕ} (f : Fin m → C(E, ℂ)) (a b : C(B, ℂ)),
    (∀ i x, (∫ k : B, a k * f i (x * k) ∂measure) = f i x) →
    (∀ i x, (∫ k : B, b k * f i (x * (k : E)⁻¹) ∂measure) = f i x) →
    ∀ (L : Subgroup Af), IsOpen (L : Set Af) → ∀ {C : Set E}, IsCompact C →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ h : E → ℂ, IsCoverTestFunction π h ∧ HasCoverFiniteProjectionSupport (π := π) L h ∧
        ∀ i x, x ∈ C →
          ‖coverRightConvolution hπ (coverLeftCompactKernelAverage B measure a
            (coverRightCompactKernelAverage B measure b h)) (f i) x - f i x‖ ≤ ε

theorem exists_coverAveragedRightConvolution_approximation_of_finite_support :
    CoverLocalizedAveragedConvolutionStatement hπ hsmooth hcalc B measure := by
  intro m f a b hafix hbfix L hL C hC ε hε
  let inc (k : B) : E := k
  have hinc : Continuous inc := continuous_subtype_val
  have hV : (fun x : E => finite F G (π x)) ⁻¹' (L : Set Af) ∈ 𝓝 (1 : E) :=
    (hL.preimage ((finite F G).continuous.comp hπ.isCoveringMap.continuous)).mem_nhds (by
      change finite F G (π 1) ∈ L
      simp only [map_one]
      exact L.one_mem)
  let M : ℝ := ∫ k, ‖a k‖ ∂measure
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨h, hh, hs, happrox⟩ :=
    exists_coverRightConvolution_approximation_in_nhds hπ hsmooth f hV
      (hC.mul (isCompact_range hinc)) hδ
  let r := coverRightCompactKernelAverage B measure b h
  have hr := isCoverTestFunction_coverRightCompactKernelAverage hπ B measure hsmooth hcalc b hh
  have hrconv (i : Fin m) (x : E) :
      coverRightConvolution hπ r (f i) x = coverRightConvolution hπ h (f i) x := by
    unfold r
    rw [coverRightConvolution_rightCompactKernelAverage hπ B measure b hh.1.1 hh.2.1 (f i).continuous]
    exact congrArg (fun v => coverRightConvolution hπ h v x) (funext (hbfix i))
  refine ⟨h, hh, hs, fun i x hx => ?_⟩
  rw [coverRightConvolution_leftCompactKernelAverage hπ B measure a hr.1.1 hr.2.1 (f i).continuous]
  change ‖(∫ k, a k * coverRightConvolution hπ r (f i) (x * inc k) ∂measure) - f i x‖ ≤ ε
  simp only [hrconv]
  let D (k : B) := coverRightConvolution hπ h (f i) (x * inc k)
  let v (k : B) := f i (x * inc k)
  have hD : Continuous D := ((coverRightConvolutionEnd hπ hsmooth hcalc hh) (f i)).continuous.comp
    (continuous_const.mul hinc)
  have hv : Continuous v := (f i).continuous.comp (continuous_const.mul hinc)
  have hint (w : B → ℂ) (hw : Continuous w) :
      Integrable (fun k => a k * w k) measure :=
    (a.continuous.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖(∫ k, a k * D k ∂measure) - f i x‖ ≤ ε
  rw [← hafix i x, ← integral_sub (hint D hD) (hint v hv)]
  calc
    _ ≤ ∫ k, δ * ‖a k‖ ∂measure := norm_integral_le_of_norm_le
      ((a.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul δ)
      (Eventually.of_forall fun k => by
        rw [← mul_sub, norm_mul, mul_comm δ]
        exact mul_le_mul_of_nonneg_left
          (happrox i _ ⟨x, hx, inc k, ⟨k, rfl⟩, rfl⟩) (norm_nonneg _))
    _ = δ * M := integral_const_mul _ _
    _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

end CompactAverages

end Langlands.Covering.CentralCover
