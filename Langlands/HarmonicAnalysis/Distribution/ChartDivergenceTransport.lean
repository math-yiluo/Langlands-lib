import Langlands.HarmonicAnalysis.Distribution.ChartTestExtensionDerivative
import Langlands.HarmonicAnalysis.Distribution.NormalizedChartDistribution
import Langlands.HarmonicAnalysis.Distribution.VectorFieldDivergenceTest

/-!
# Distributional vector-field derivatives in normalized charts

The chart Jacobian relates the divergences of corresponding vector fields.
Dividing out the Jacobian in chart tests then intertwines the
distributional derivatives.
-/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Langlands.HarmonicAnalysis

variable {E X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {e : OpenPartialHomeomorph E X}
  (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
  (L : E ≃L[ℝ] X)

include he hei in
/-- In the coordinate field direction, the logarithmic derivative of the
absolute Jacobian is the ambient divergence minus the chart divergence. -/
theorem fderiv_chartAbsJacobian_chartVectorField {V : X → X}
    (hV : ContDiffOn ℝ ∞ V e.target) {x : E} (hx : x ∈ e.source) :
    fderiv ℝ (chartAbsJacobian L e) x (chartVectorField e V x) =
      chartAbsJacobian L e x *
        (vectorFieldDivergence V (e x) - vectorFieldDivergence (chartVectorField e V) x) := by
  let W := chartVectorField e V
  let K := fderiv ℝ e x
  let J := fderiv ℝ e.symm (e x)
  let H := fderiv ℝ (fderiv ℝ e) x
  let C := fderiv ℝ W x
  let B := fderiv ℝ V (e x)
  have hK : HasFDerivAt e K x :=
    ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he₂ : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source := he.fderiv_of_isOpen e.open_source (by simp)
  have hH : HasFDerivAt (fderiv ℝ e) H x :=
    ((he₂.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hW : ContDiffOn ℝ ∞ W e.source := contDiffOn_chartVectorField he hei hV
  have hC : HasFDerivAt W C x :=
    ((hW.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt V B (e x) :=
    ((hV.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
      (by simp)).hasFDerivAt
  have hlocal : (fun y => fderiv ℝ e y (W y)) =ᶠ[𝓝 x] fun y => V (e y) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    have h := fderiv_chart_symm_apply_fderiv (e := e.symm) hei he
      (e.map_source hy) (V (e y))
    simpa only [e.symm_symm, e.left_inv hy, W, chartVectorField] using h
  have hchain := (hH.clm_apply hC).unique ((hB.comp x hK).congr_of_eventuallyEq hlocal)
  have hcomp : J.comp (H (W x)) = J.comp (B.comp K) - C := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun hchain v
    change K (C v) + H v (W x) = B (K v) at hv
    have hsymm := (he.contDiffAt (e.open_source.mem_nhds hx)).isSymmSndFDerivAt
      (by simp) (W x) v
    change H (W x) v = H v (W x) at hsymm
    rw [← hsymm] at hv
    have hJ := congrArg J hv
    rw [map_add, fderiv_chart_symm_apply_fderiv he hei hx (C v)] at hJ
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hJ)
  let Q := chartFDerivEquiv he hei hx
  have hconj : (J.comp (B.comp K)).toLinearMap = Q.symm.toLinearEquiv.conj B.toLinearMap := rfl
  rw [fderiv_chartAbsJacobian_apply he hei L hx, show chartVectorField e V x = W x from rfl,
    hcomp, ContinuousLinearMap.toLinearMap_sub, map_sub, hconj, LinearMap.trace_conj']
  rfl

variable [FiniteDimensional ℝ X] {Ω : Opens E} (hΩ : Ω ≤ chartSource e)

/-- A chart test divided by the absolute Jacobian, transported to the
ambient space and extended by zero. -/
def jacobianNormalizedChartTestCLM : 𝓓(Ω, ℝ) →L[ℝ] 𝓓((⊤ : Opens X), ℝ) :=
  (chartTestToFullCLM e hei).comp ((TestFunction.monoCLM ℝ).comp
    (localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L hΩ)))

/-- The pointwise transpose transport formula for a field smooth on the chart target. -/
theorem jacobianNormalizedChartTestCLM_vectorFieldDivergenceTest_apply
    {V : X → X} (hV : ContDiffOn ℝ ∞ V e.target) (f : 𝓓(Ω, ℝ)) (y : X) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei hV
    let g := jacobianNormalizedChartTestCLM he hei L hΩ f
    jacobianNormalizedChartTestCLM he hei L hΩ (vectorFieldDivergenceTest (hW.mono hΩ) f) y =
      -(fderiv ℝ g y (V y) + g y * vectorFieldDivergence V y) := by
  let W := chartVectorField e V
  let hW : ContDiffOn ℝ ∞ W e.source := contDiffOn_chartVectorField he hei hV
  let J := chartAbsJacobian L e
  let hJi := contDiffOn_inv_chartAbsJacobian he hei L hΩ
  let hV' : ContDiffOn ℝ ∞ (vectorFieldDivergence V) e.target :=
    contDiffOn_vectorFieldDivergence (Ω := chartTarget e) hV
  let hT : ContDiffOn ℝ ∞ (vectorFieldDivergence V ∘ e) e.source :=
    hV'.comp he (fun _ hx => e.map_source hx)
  let S : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(chartSource e, ℝ) :=
    (TestFunction.monoCLM ℝ).comp (localScalarMultiplierCLM hJi)
  have hS (f : 𝓓(Ω, ℝ)) (x : E) : S f x = f x * (J x)⁻¹ := by
    have h := congrFun (show
        ((TestFunction.monoCLM ℝ (localScalarMultiplierCLM hJi f) :
          𝓓(chartSource e, ℝ)) : E → ℝ) = localScalarMultiplierCLM hJi f from by simp [hΩ]) x
    exact h.trans (localScalarMultiplierCLM_apply _ _ _)
  have hff : (f : E → ℝ) = (S f : E → ℝ) * J := by
    funext x
    change f x = S f x * J x
    by_cases hx : x ∈ Ω
    · rw [hS, mul_assoc, inv_mul_cancel₀ (chartAbsJacobian_pos he hei L (hΩ hx)).ne', mul_one]
    · have hfx : f x = 0 := f.zero_on_compl hx
      rw [hS, hfx, zero_mul, zero_mul]
  have hψ : S (vectorFieldDivergenceTest (hW.mono hΩ) f) =
      -(smoothVectorFieldDerivativeTest hW (S f) + localScalarMultiplierCLM hT (S f)) := by
    ext x
    change S (vectorFieldDivergenceTest (hW.mono hΩ) f) x =
      -(fderiv ℝ (S f) x (W x) + S f x * vectorFieldDivergence V (e x))
    by_cases hx : x ∈ Ω
    · have hJ : HasFDerivAt J (fderiv ℝ J x) x :=
        (((contDiffOn_chartAbsJacobian he hei L).contDiffAt
          (e.open_source.mem_nhds (hΩ hx))).differentiableAt (by simp)).hasFDerivAt
      have hSf := ((S f).contDiff.differentiable (by simp) x).hasFDerivAt
      have hdf := hSf.mul hJ
      change HasFDerivAt ((S f : E → ℝ) * J) _ x at hdf
      rw [← hff] at hdf
      have hJd := fderiv_chartAbsJacobian_chartVectorField he hei L hV (hΩ hx)
      rw [hS, vectorFieldDivergenceTest_apply, hdf.fderiv]
      have hfx : f x = S f x * J x := congrFun hff x
      have hJd' : fderiv ℝ J x (W x) =
          J x * (vectorFieldDivergence V (e x) - vectorFieldDivergence W x) := hJd
      simp only [add_apply, smul_apply, smul_eq_mul, hJd', hfx]
      have hJne : J x ≠ 0 := (chartAbsJacobian_pos he hei L (hΩ hx)).ne'
      field_simp [hJne]
      ring
    · have hzero : (S f : E → ℝ) = localScalarMultiplierCLM hJi f := by
        funext y
        rw [hS, localScalarMultiplierCLM_apply]
      have hn : x ∉ tsupport (S f : E → ℝ) := by
        rw [hzero]
        exact fun h => hx ((localScalarMultiplierCLM hJi f).tsupport_subset h)
      have hfx : f x = 0 := f.zero_on_compl hx
      have hgx : vectorFieldDivergenceTest (hW.mono hΩ) f x = 0 :=
        (vectorFieldDivergenceTest (hW.mono hΩ) f).zero_on_compl hx
      simp only [hS, hgx, fderiv_of_notMem_tsupport ℝ hn, zero_apply, hfx, zero_mul,
        add_zero, neg_zero]
  change chartTestToFullCLM e hei (S (vectorFieldDivergenceTest (hW.mono hΩ) f)) y =
    -(fderiv ℝ (chartTestToFullCLM e hei (S f)) y (V y) +
      chartTestToFullCLM e hei (S f) y * vectorFieldDivergence V y)
  rw [hψ, map_neg, map_add, neg_apply, add_apply]
  by_cases hy : y ∈ e.target
  · rw [chartTestToFullCLM_apply_of_mem e hei _ hy, smoothVectorFieldDerivativeTest_apply,
      chartTestToFullCLM_apply_of_mem e hei _ hy, chartTestToFullCLM_apply_of_mem e hei (S f) hy,
      localScalarMultiplierCLM_apply, fderiv_chartTestToFullCLM e hei (S f) hy]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, W, chartVectorField, e.right_inv hy]
  · have hn : y ∉ tsupport (chartTestToFullCLM e hei (S f) : X → ℝ) := by
      intro hs
      obtain ⟨x, hx, rfl⟩ := tsupport_chartTestToFullCLM_subset e hei (S f) hs
      exact hy (e.map_source ((S f).tsupport_subset hx))
    simp only [chartTestToFullCLM_apply_of_notMem e hei _ hy,
      fderiv_of_notMem_tsupport ℝ hn, zero_apply, zero_mul, add_zero]

/-- Jacobian-normalized test transport intertwines the negative
divergence-corrected derivatives of corresponding vector fields. -/
theorem jacobianNormalizedChartTestCLM_comp_vectorFieldDivergenceTest
    {V : X → X} (hV : ContDiff ℝ ∞ V) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei hV.contDiffOn
    (jacobianNormalizedChartTestCLM he hei L hΩ).comp
      (vectorFieldDivergenceTest (hW.mono hΩ)) =
    (vectorFieldDivergenceTest hV.contDiffOn).comp
      (jacobianNormalizedChartTestCLM he hei L hΩ) := by
  apply ContinuousLinearMap.ext
  intro f
  ext y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, vectorFieldDivergenceTest_apply]
  exact jacobianNormalizedChartTestCLM_vectorFieldDivergenceTest_apply
    he hei L hΩ hV.contDiffOn f y

/-- The corresponding derivatives of distributions commute with
restriction to a Jacobian-normalized chart. -/
theorem jacobianNormalizedChartDistribution_comp_vectorFieldDivergenceTest
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : 𝓓'((⊤ : Opens X), F)) {V : X → X} (hV : ContDiff ℝ ∞ V) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei hV.contDiffOn
    (jacobianNormalizedChartDistribution he hei L hΩ D).comp
      (vectorFieldDivergenceTest (hW.mono hΩ)) =
    jacobianNormalizedChartDistribution he hei L hΩ
      (D.comp (vectorFieldDivergenceTest hV.contDiffOn)) := by
  apply DFunLike.ext
  intro f
  change D (((jacobianNormalizedChartTestCLM he hei L hΩ).comp
    (vectorFieldDivergenceTest
      ((contDiffOn_chartVectorField he hei hV.contDiffOn).mono hΩ))) f) =
    D (((vectorFieldDivergenceTest hV.contDiffOn).comp
      (jacobianNormalizedChartTestCLM he hei L hΩ)) f)
  rw [jacobianNormalizedChartTestCLM_comp_vectorFieldDivergenceTest he hei L hΩ hV]

end Langlands.HarmonicAnalysis
