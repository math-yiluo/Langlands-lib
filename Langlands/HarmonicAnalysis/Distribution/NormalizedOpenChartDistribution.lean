import Langlands.HarmonicAnalysis.Distribution.ChartDivergenceTransport
import Langlands.HarmonicAnalysis.Distribution.OpenTestChartTransport

/-!
# Jacobian-normalized distributions in open domains

The normalized transport of chart tests into an open ambient domain has
the same divergence intertwining formula as transport into the full
ambient space.
-/

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {E X F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : OpenPartialHomeomorph E X} {A : Opens X} {U U₀ : Opens E}
  (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
  (L : E ≃L[ℝ] X) (hU : U ≤ chartSource e) (hA : e.target ⊆ A)

/-- Multiply a chart test by the inverse absolute Jacobian and push it
into the ambient open domain. -/
def jacobianNormalizedOpenChartTestCLM : 𝓓(U, ℝ) →L[ℝ] 𝓓(A, ℝ) :=
  (chartTestToOpenCLM e hei hA).comp ((TestFunction.monoCLM ℝ).comp
    (localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L hU)))

theorem coe_jacobianNormalizedOpenChartTestCLM (f : 𝓓(U, ℝ)) :
    (jacobianNormalizedOpenChartTestCLM he hei L hU hA f : X → ℝ) =
      jacobianNormalizedChartTestCLM he hei L hU f :=
  coe_chartTestToOpenCLM e hei hA
    (TestFunction.monoCLM ℝ (localScalarMultiplierCLM
      (contDiffOn_inv_chartAbsJacobian he hei L hU) f))

/-- The Jacobian-normalized restriction of a distribution from an open
ambient domain to an open subset of a smooth coordinate chart. -/
def jacobianNormalizedOpenChartDistribution (D : 𝓓'(A, F)) : 𝓓'(U, F) :=
  D.comp (jacobianNormalizedOpenChartTestCLM he hei L hU hA)

section Divergence

variable [FiniteDimensional ℝ X]

/-- Open chart transport intertwines the divergence-corrected derivatives of an ambient
vector field smooth on the ambient test domain and its coordinate expression. -/
theorem jacobianNormalizedOpenChartTestCLM_comp_vectorFieldDivergenceTest_of_contDiffOn
    {V : X → X} (hV : ContDiffOn ℝ ∞ V A) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei (hV.mono hA)
    (jacobianNormalizedOpenChartTestCLM he hei L hU hA).comp
      (vectorFieldDivergenceTest (hW.mono hU)) =
    (vectorFieldDivergenceTest hV).comp
      (jacobianNormalizedOpenChartTestCLM he hei L hU hA) := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [congrFun (coe_jacobianNormalizedOpenChartTestCLM he hei L hU hA _) x,
    vectorFieldDivergenceTest_apply, coe_jacobianNormalizedOpenChartTestCLM]
  exact jacobianNormalizedChartTestCLM_vectorFieldDivergenceTest_apply
    he hei L hU (hV.mono hA) f x

/-- Distributional vector-field derivatives commute with normalized open-chart restriction. -/
theorem jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest_of_contDiffOn
    (D : 𝓓'(A, F)) {V : X → X} (hV : ContDiffOn ℝ ∞ V A) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei (hV.mono hA)
    (jacobianNormalizedOpenChartDistribution he hei L hU hA D).comp
      (vectorFieldDivergenceTest (hW.mono hU)) =
    jacobianNormalizedOpenChartDistribution he hei L hU hA
      (D.comp (vectorFieldDivergenceTest hV)) := by
  apply DFunLike.ext
  intro f
  exact congrArg D (DFunLike.congr_fun
    (jacobianNormalizedOpenChartTestCLM_comp_vectorFieldDivergenceTest_of_contDiffOn
      he hei L hU hA hV) f)

theorem jacobianNormalizedOpenChartTestCLM_comp_vectorFieldDivergenceTest
    {V : X → X} (hV : ContDiff ℝ ∞ V) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei hV.contDiffOn
    (jacobianNormalizedOpenChartTestCLM he hei L hU hA).comp
      (vectorFieldDivergenceTest (hW.mono hU)) =
    (vectorFieldDivergenceTest hV.contDiffOn).comp
      (jacobianNormalizedOpenChartTestCLM he hei L hU hA) :=
  jacobianNormalizedOpenChartTestCLM_comp_vectorFieldDivergenceTest_of_contDiffOn
    he hei L hU hA hV.contDiffOn

theorem jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest
    (D : 𝓓'(A, F)) {V : X → X} (hV : ContDiff ℝ ∞ V) :
    let hW : ContDiffOn ℝ ∞ (chartVectorField e V) e.source :=
      contDiffOn_chartVectorField he hei hV.contDiffOn
    (jacobianNormalizedOpenChartDistribution he hei L hU hA D).comp
      (vectorFieldDivergenceTest (hW.mono hU)) =
    jacobianNormalizedOpenChartDistribution he hei L hU hA
      (D.comp (vectorFieldDivergenceTest hV.contDiffOn)) :=
  jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest_of_contDiffOn
    he hei L hU hA D hV.contDiffOn

end Divergence

theorem tsupport_jacobianNormalizedOpenChartTestCLM_subset (f : 𝓓(U, ℝ)) :
    tsupport (jacobianNormalizedOpenChartTestCLM he hei L hU hA f) ⊆ e '' tsupport f := by
  let g := localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L hU) f
  have hg : tsupport g ⊆ tsupport f := tsupport_mul_subset_left
  have hg' : ((TestFunction.monoCLM ℝ g : 𝓓(chartSource e, ℝ)) : E → ℝ) = g := by
    simp [hU]
  rw [coe_jacobianNormalizedOpenChartTestCLM]
  change tsupport (chartTestToFullCLM e hei (TestFunction.monoCLM ℝ g)) ⊆ e '' tsupport f
  exact (tsupport_chartTestToFullCLM_subset e hei _).trans (image_mono (by rwa [hg']))

theorem isVanishingOn_jacobianNormalizedOpenChartDistribution (D : 𝓓'(A, F))
    {s : Set X} {t : Set E} (hD : Distribution.IsVanishingOn D s)
    (hst : e '' (t ∩ (U : Set E)) ⊆ s) :
    Distribution.IsVanishingOn (jacobianNormalizedOpenChartDistribution he hei L hU hA D) t := by
  intro f hf
  exact hD _ ((tsupport_jacobianNormalizedOpenChartTestCLM_subset he hei L hU hA f).trans
    ((image_mono (subset_inter hf f.tsupport_subset)).trans hst))

theorem jacobianNormalizedOpenChartDistribution_mono (hsmall : U₀ ≤ U) (D : 𝓓'(A, F)) :
    (jacobianNormalizedOpenChartDistribution he hei L hU hA D).comp
        (TestFunction.monoCLM ℝ (Ω₁ := U₀) (n₁ := ⊤)) =
      jacobianNormalizedOpenChartDistribution he hei L (hsmall.trans hU) hA D := by
  apply DFunLike.ext
  intro f
  let g : 𝓓(U, ℝ) := TestFunction.monoCLM ℝ f
  have hg : (g : E → ℝ) = f := by simp [g, hsmall]
  let w := localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L hU) g
  let w₀ := localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L (hsmall.trans hU)) f
  have hmono : (TestFunction.monoCLM ℝ w : 𝓓(chartSource e, ℝ)) =
      TestFunction.monoCLM ℝ w₀ := by
    ext x
    simp only [TestFunction.monoCLM_apply, le_refl, hU, hsmall.trans hU, and_true, ite_true,
      w, w₀, localScalarMultiplierCLM_apply, congrFun hg]
  change D (chartTestToOpenCLM e hei hA (TestFunction.monoCLM ℝ w)) =
    D (chartTestToOpenCLM e hei hA (TestFunction.monoCLM ℝ w₀))
  rw [hmono]

/-- Zero normalized restriction implies ambient vanishing on the image
of the coordinate domain. -/
theorem isVanishingOn_image_of_jacobianNormalizedOpenChartDistribution_eq_zero
    (D : 𝓓'(A, F)) (hD : jacobianNormalizedOpenChartDistribution he hei L hU hA D = 0) :
    Distribution.IsVanishingOn D (e '' (U : Set E)) := by
  intro f hf
  have hft : tsupport f ⊆ e.target := by
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := hf hx
    exact e.map_source (hU hz)
  let f' : 𝓓(chartTarget e, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hft⟩
  let g := pullbackChartTestCLM e he f'
  have hg : tsupport g ⊆ U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := tsupport_pullbackChartTestCLM_subset e he f' hz
    obtain ⟨y, hy, rfl⟩ := hf hx
    rwa [e.left_inv (hU hy)]
  let u : 𝓓(U, ℝ) := ⟨g, g.contDiff, g.hasCompactSupport, hg⟩
  let φ := localScalarMultiplierCLM ((contDiffOn_chartAbsJacobian he hei L).mono hU) u
  have hu : localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hei L hU) φ = u := by
    ext z
    simp only [φ, localScalarMultiplierCLM_apply]
    by_cases hz : z ∈ U
    · rw [mul_assoc, mul_inv_cancel₀ (chartAbsJacobian_pos he hei L (hU hz)).ne', mul_one]
    · simp [u.zero_on_compl hz]
  have hmono : (TestFunction.monoCLM ℝ u : 𝓓(chartSource e, ℝ)) = g := by
    ext z
    exact congrFun (show ((TestFunction.monoCLM ℝ u : 𝓓(chartSource e, ℝ)) : E → ℝ) =
      u by simp [hU]) z
  have heq : chartTestToOpenCLM e hei hA g = f := by
    ext x
    rw [congrFun (coe_chartTestToOpenCLM e hei hA g)]
    by_cases hx : x ∈ e.target
    · rw [chartTestToFullCLM_apply_of_mem e hei g hx]
      change pullbackChartTestCLM e he f' (e.symm x) = f x
      rw [pullbackChartTestCLM_apply_of_mem e he f' (e.map_target hx), e.right_inv hx]
      rfl
    · rw [chartTestToFullCLM_apply_of_notMem e hei g hx]
      exact (image_eq_zero_of_notMem_tsupport (fun hy => hx (hft hy))).symm
  have hz : jacobianNormalizedOpenChartDistribution he hei L hU hA D φ = 0 := by
    rw [hD]
    rfl
  change D (chartTestToOpenCLM e hei hA
    (TestFunction.monoCLM ℝ (localScalarMultiplierCLM
      (contDiffOn_inv_chartAbsJacobian he hei L hU) φ))) = 0 at hz
  rwa [hu, hmono, heq] at hz

end Langlands.HarmonicAnalysis
