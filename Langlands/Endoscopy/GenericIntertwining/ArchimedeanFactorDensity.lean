import Langlands.Endoscopy.GenericIntertwining.ArchimedeanContractingChart

/-! # Haar density of ordered products in contracting coordinates -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.ContractingChart

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group N] [TopologicalSpace N] (C : ContractingChart E N)

/-- Multiplication in the linear coordinates of the chart. -/
def law (z : E × E) : E := C.chart.symm (C.chart z.1 * C.chart z.2)

theorem law_deriv :
    HasFDerivAt C.law (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) 0 := by
  let D := fderiv ℝ C.law 0
  have hd : HasFDerivAt C.law D 0 :=
    ((show ContDiff ℝ 1 C.law from C.smooth).differentiable (by simp) 0).hasFDerivAt
  have restrict (T : E →L[ℝ] E × E) (h : C.law ∘ T = id) (x : E) : D (T x) = x := by
    have hd' : HasFDerivAt C.law D (T 0) := by rw [map_zero]; exact hd
    have ht := hd'.comp 0 T.hasFDerivAt
    rw [h] at ht
    exact DFunLike.congr_fun (ht.unique (hasFDerivAt_id _)) x
  have hl (x : E) : D (x, 0) = x :=
    restrict ((ContinuousLinearMap.id ℝ E).prod 0) (by ext; simp [law, C.zero]) x
  have hr (y : E) : D (0, y) = y :=
    restrict ((0 : E →L[ℝ] E).prod (.id ℝ E)) (by ext; simp [law, C.zero]) y
  have he : D = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    change D (x, y) = x + y
    simpa [hl, hr] using D.map_add (x, 0) (0, y)
  rw [← he]
  exact hd

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bijective ordered factorization by equivariant linear summands has unit Jacobian. -/
theorem measurePreserving_law (μ : Measure E) [IsAddHaarMeasure μ]
    (L R : E →L[ℝ] E) (hs : ∀ x, L x + R x = x)
    (hl : ∀ t x, L (C.δ t x) = C.δ t (L x)) (hr : ∀ t x, R (C.δ t x) = C.δ t (R x))
    (hb : Function.Bijective (fun x => C.law (L x, R x))) :
    MeasurePreserving (fun x => C.law (L x, R x)) μ μ := by
  let f := C.law ∘ (L.prod R)
  have hc : ContDiff ℝ 1 f := C.smooth.comp (L.prod R).contDiff
  have hd : HasFDerivAt f (.id ℝ E) 0 := by
    have h := C.law_deriv
    rw [← (L.prod R).map_zero] at h
    have he : (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
        (L.prod R) = .id ℝ E := by ext x; exact hs x
    rw [← he]
    exact h.comp 0 (L.prod R).hasFDerivAt
  refine measurePreserving_of_contraction μ (fun _ : E => f) (hc.comp contDiff_snd) hd
    C.δ C.tendsto 0 (fun _ => 0) tendsto_const_nhds ?_ hb
  intro t x
  change C.law (L (C.δ t x), R (C.δ t x)) = C.δ t (C.law (L x, R x))
  rw [hl, hr]
  exact C.equivariant t (L x) (R x)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.ContractingChart
