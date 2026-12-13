import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartDistribution
import Langlands.HarmonicAnalysis.Distribution.ProductFactorLocalDensity
import Langlands.HarmonicAnalysis.Distribution.ProductTestKernel
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Integral formulas in a Jacobian-normalized open chart -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {A : Opens X} {U : Opens E}

/-- An integral identity for every real test supported inside a specified set.
This only records the identity, with integrability hypotheses kept separate. -/
def HasTestIntegralOn (μ : Measure X) (D : 𝓓'(A, ℂ)) (s : Set X) (v : X → ℂ) : Prop :=
  ∀ f : 𝓓(A, ℝ), tsupport f ⊆ s → D f = ∫ x, (f x : ℂ) * v x ∂μ

section Chart

variable [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph E X}
  (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
  (L : E ≃L[ℝ] X) (hU : U ≤ chartSource e) (hA : e.target ⊆ A)
  (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "J" => jacobianNormalizedOpenChartTestCLM he hei L hU hA

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
theorem jacobianNormalizedOpenChartTestCLM_apply_image (f : 𝓓(U, ℝ)) {x : E} (hx : x ∈ U) :
    J f (e x) = f x * (chartAbsJacobian L e x)⁻¹ := by
  rw [coe_jacobianNormalizedOpenChartTestCLM]
  change chartTestToFullCLM e hei (TestFunction.monoCLM ℝ
    (localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L hU) f)) (e x) = _
  rw [chartTestToFullCLM_apply_of_mem e hei _ (e.map_source (hU hx)), e.left_inv (hU hx)]
  simp [hU, localScalarMultiplierCLM_apply]

/-- The measure on the ambient space is obtained by the same linear identification
that defines the absolute chart Jacobian. The Jacobian cancels on tests. -/
theorem integral_jacobianNormalizedOpenChartTestCLM (v : X → ℂ) (f : 𝓓(U, ℝ)) :
    (∫ y, (J f y : ℂ) * v y ∂μ.map L) = ∫ x, (f x : ℂ) * v (e x) ∂μ := by
  let p := L.symm ∘ e
  let dp := fun x => L.symm.toContinuousLinearMap.comp (fderiv ℝ e x)
  let g := fun x => (J f (L x) : ℂ) * v (L x)
  have hd : ∀ x ∈ (U : Set E), HasFDerivWithinAt p (dp x) U x := by
    intro x hx
    have h := (he.contDiffAt (e.open_source.mem_nhds (hU hx))).differentiableAt (by simp)
    exact (L.symm.hasFDerivAt.comp x h.hasFDerivAt).hasFDerivWithinAt
  have hinj : InjOn p U := fun _ hx _ hy h => e.injOn (hU hx) (hU hy) (L.symm.injective h)
  have hs : ∀ x ∉ p '' (U : Set E), g x = 0 := by
    intro x hx
    have hn : L x ∉ tsupport (J f) := by
      intro h
      obtain ⟨z, hz, hez⟩ := tsupport_jacobianNormalizedOpenChartTestCLM_subset he hei L hU hA f h
      exact hx ⟨z, f.tsupport_subset hz, by simp [p, hez]⟩
    simp [g, image_eq_zero_of_notMem_tsupport hn]
  have hL : Topology.IsClosedEmbedding (L : E → X) := L.toHomeomorph.isClosedEmbedding
  rw [hL.integral_map]
  change (∫ x, g x ∂μ) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    integral_image_eq_integral_abs_det_fderiv_smul μ U.isOpen.measurableSet hd hinj]
  have hz : ∀ x ∉ (U : Set E), (f x : ℂ) * v (e x) = 0 := by
    intro x hx
    simp [show f x = 0 from f.zero_on_compl hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro x hx
  change chartAbsJacobian L e x • g (p x) = _
  simp only [p, g, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
    jacobianNormalizedOpenChartTestCLM_apply_image he hei L hU hA f hx,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hn := Complex.ofReal_ne_zero.mpr (chartAbsJacobian_pos he hei L (hU hx)).ne'
  field_simp

/-- Pull a local integral formula back to the model coordinates. -/
theorem HasTestIntegralOn.normalizedChart {D : 𝓓'(A, ℂ)} {s : Set X} {v : X → ℂ}
    (hD : HasTestIntegralOn (μ.map L) D s v) {t : Set E} {w : E → ℂ}
    (ht : MapsTo e ((U : Set E) ∩ t) s) (hw : EqOn (v ∘ e) w ((U : Set E) ∩ t)) :
    HasTestIntegralOn μ (jacobianNormalizedOpenChartDistribution he hei L hU hA D) t w := by
  intro f hf
  have hsub : tsupport (J f) ⊆ s := by
    refine (tsupport_jacobianNormalizedOpenChartTestCLM_subset he hei L hU hA f).trans ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ht ⟨f.tsupport_subset hx, hf hx⟩
  change D (J f) = _
  rw [hD _ hsub, integral_jacobianNormalizedOpenChartTestCLM]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · rw [show v (e x) = w x from hw ⟨f.tsupport_subset hx, hf hx⟩]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end Chart

section Product

variable [FiniteDimensional ℝ X] {μ : Measure E} [SFinite μ] {ν : Measure X}
  [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure]

/-- Recover the integral formula for a distribution on the base of a product
from its pullback by the first projection. -/
theorem HasTestIntegralOn.of_productFiberIntegralTest
    {D : 𝓓'(productTestDomain U A, ℂ)} {S : 𝓓'(U, ℂ)}
    {s : Set E} {v : E → ℂ}
    (hD : HasTestIntegralOn (μ.prod ν) D (Prod.fst ⁻¹' s) (v ∘ Prod.fst))
    (hS : ∀ g, D g = S (productFiberIntegralTest ν g))
    (hv : LocallyIntegrableOn v U μ) (hA : (A : Set X).Nonempty) :
    HasTestIntegralOn μ S s v := by
  intro f hf
  obtain ⟨x, hx⟩ := hA
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest (V := A) ν hx
  let g := productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ) f
  have hg (p : E × X) : g p = χ p.2 * f p.1 := rfl
  have hsub : tsupport g ⊆ Prod.fst ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport f).preimage continuous_fst)
    intro p hp
    by_contra hn
    exact hp (by rw [hg, image_eq_zero_of_notMem_tsupport hn, mul_zero])
  have heq : productFiberIntegralTest ν g = f := by
    ext z
    rw [productFiberIntegralTest_apply]
    simp only [hg, integral_mul_const, hχ, one_mul]
  have h := hD g (hsub.trans (preimage_mono hf))
  change D g = ∫ p, (g p : ℂ) * v p.1 ∂(μ.prod ν) at h
  rwa [hS, ← integral_productFiberIntegralTest_mul hv g, heq] at h

end Product

end Langlands.HarmonicAnalysis
