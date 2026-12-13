import Langlands.HarmonicAnalysis.Distribution.ProductFiberIntegral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Locally integrable densities under product test integration -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Local representation of a real-test complex distribution by a measurable,
locally integrable density. -/
def IsLocallyIntegrableRealTestDensity {U : Opens X} (μ : Measure X)
    (D : 𝓓'(U, ℂ)) (s : Set X) (v : X → ℂ) : Prop :=
  Measurable v ∧ LocallyIntegrableOn v s μ ∧ ∀ f : 𝓓(U, ℝ),
    tsupport (f : X → ℝ) ⊆ s → D f = ∫ x, (f x : ℂ) * v x ∂μ

variable [FiniteDimensional ℝ Y] {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsLocallyFiniteMeasure ν]
  {U : Opens X} {V : Opens Y}

omit [NormedSpace ℝ X] [BorelSpace X] in
/-- The pullback of a local density by the first projection is
locally integrable in the product of the open sets. -/
theorem locallyIntegrableOn_fst_prod {v : X → ℂ} (hv : LocallyIntegrableOn v U μ) :
    LocallyIntegrableOn (v ∘ Prod.fst) (productTestDomain U V) (μ.prod ν) := by
  intro p hp
  obtain ⟨s, hs, hsi⟩ := hv p.1 hp.1
  have hs' : s ∈ 𝓝 p.1 := (U.isOpen.nhdsWithin_eq hp.1) ▸ hs
  obtain ⟨s₀, hs₀s, hs₀o, hs₀⟩ := mem_nhds_iff.mp hs'
  obtain ⟨t, ht, _, htK⟩ := local_compact_nhds (V.isOpen.mem_nhds hp.2)
  have hfin : IsFiniteMeasure (ν.restrict t) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact htK.measure_lt_top⟩
  refine ⟨s₀ ×ˢ t, nhdsWithin_le_nhds ?_, ?_⟩
  · exact prod_mem_nhds (hs₀o.mem_nhds hs₀) ht
  · rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hsi.mono_set hs₀s).comp_fst (ν.restrict t)

set_option maxHeartbeats 850000 in
/-- Integrating a product test in its second variable before pairing
with a local density agrees with the pairing in the product measure. -/
theorem integral_productFiberIntegralTest_mul {v : X → ℂ}
    (hv : LocallyIntegrableOn v U μ) (g : 𝓓(productTestDomain U V, ℝ)) :
    (∫ x, (productFiberIntegralTest ν g x : ℂ) * v x ∂μ) =
      ∫ p, (g p : ℂ) * v p.1 ∂(μ.prod ν) := by
  let w (p : X × Y) := (g p : ℂ) * v p.1
  have hloc : LocallyIntegrableOn (v ∘ Prod.fst) (productTestDomain U V) (μ.prod ν) :=
    locallyIntegrableOn_fst_prod hv
  let K := tsupport (g : X × Y → ℝ)
  have hK : IsCompact K := g.hasCompactSupport
  have hKV : K ⊆ productTestDomain U V := g.tsupport_subset
  have hvi := hloc.integrableOn_compact_subset hKV hK
  have hgC : Continuous (fun p => (g p : ℂ)) := Complex.continuous_ofReal.comp g.continuous
  have hgc : HasCompactSupport (fun p => (g p : ℂ)) := g.hasCompactSupport.comp_left Complex.ofReal_zero
  have hws : support w ⊆ K := by
    intro p hp
    by_contra hn
    exact hp (by simp [w, image_eq_zero_of_notMem_tsupport hn])
  have hw : Integrable w (μ.prod ν) := (integrableOn_iff_integrable_of_support_subset hws).mp
    (hvi.smul_of_top_right (hgC.memLp_top_of_hasCompactSupport hgc _))
  rw [integral_prod w hw]
  apply integral_congr_ae
  filter_upwards with x
  rw [productFiberIntegralTest_apply, ← integral_complex_ofReal]
  exact (integral_mul_const _ _).symm

end Langlands.HarmonicAnalysis
