import Langlands.HarmonicAnalysis.Distribution.LinearTestCoordinates
import Langlands.HarmonicAnalysis.Distribution.VectorFieldDivergenceTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts for the divergence-corrected test operator -/

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

private theorem sum_test_apply {ι : Type*} [Fintype ι] (f : ι → 𝓓(Ω, ℝ)) (x : E) :
    (∑ i, f i) x = ∑ i, f i x := by
  change (FunLike.coeAddMonoidHom 𝓓(Ω, ℝ) E ℝ (∑ i, f i)) x = _
  rw [map_sum, Finset.sum_apply]
  rfl

variable [FiniteDimensional ℝ E]

private theorem vectorFieldDivergence_eq_sum_coordinates
    {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) {x : E} (hx : x ∈ Ω) :
    let b := Module.finBasis ℝ E
    ∑ i, fderiv ℝ (fun y ↦ b.repr (V y) i) x (b i) = vectorFieldDivergence V x := by
  intro b
  have hD := ((hV.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [vectorFieldDivergence, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  let c := (b.coord i).toContinuousLinearMap
  change fderiv ℝ (c ∘ V) x (b i) = _
  rw [(c.hasFDerivAt.comp x hD).fderiv, ContinuousLinearMap.comp_apply, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  rfl

/-- In a constant basis the dual operator differentiates each coordinate of `f V`,
with an overall negative sign. -/
theorem vectorFieldDivergenceTest_eq_neg_sum_lineDeriv
    {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) (f : 𝓓(Ω, ℝ)) :
    let b := Module.finBasis ℝ E
    vectorFieldDivergenceTest hV f =
      -∑ i, TestFunction.lineDerivCLM ℝ (b i) (localScalarMultiplierCLM
        ((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hV) f) := by
  intro b
  let c (i : Fin (finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let hc (i : Fin (finrank ℝ E)) := (c i).contDiff.comp_contDiffOn hV
  let fV (i : Fin (finrank ℝ E)) := localScalarMultiplierCLM (hc i) f
  ext x
  change vectorFieldDivergenceTest hV f x =
    -(∑ i, TestFunction.lineDerivCLM ℝ (b i) (fV i)) x
  by_cases hx : x ∈ Ω
  · have hf := (f.contDiff.differentiable (by simp) x).hasFDerivAt
    have hd (i : Fin (finrank ℝ E)) :
        fderiv ℝ (fV i) x (b i) =
          c i (V x) * fderiv ℝ f x (b i) + f x * fderiv ℝ (c i ∘ V) x (b i) := by
      have hci := (((hc i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt
      change fderiv ℝ ((f : E → ℝ) * ((c i : E → ℝ) ∘ V)) x (b i) = _
      rw [(hf.mul hci).fderiv]
      simp [smul_eq_mul, add_comm]
    have hsum : ∑ i, c i (V x) * fderiv ℝ f x (b i) = fderiv ℝ f x (V x) := by
      simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
      exact congrArg (fderiv ℝ f x) (b.sum_repr (V x))
    have hdiv := vectorFieldDivergence_eq_sum_coordinates hV hx
    change (∑ i, fderiv ℝ (c i ∘ V) x (b i)) = _ at hdiv
    simp only [vectorFieldDivergenceTest_apply, sum_test_apply, lineDerivCLM_smoothTest_apply, hd,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hdiv]
  · rw [(vectorFieldDivergenceTest hV f).zero_on_compl hx, TestFunction.zero_on_compl _ hx]
    exact neg_zero.symm

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem integrable_mul_tests (f g : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * g x) μ :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- The divergence-corrected operator and differentiation in the vector field
are transposes under integration against a constant Haar density. -/
theorem integral_vectorFieldDivergenceTest_mul
    {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) (f g : 𝓓(Ω, ℝ)) :
    ∫ x, vectorFieldDivergenceTest hV f x * g x ∂μ =
      ∫ x, f x * smoothRealVectorFieldTestCLM hV g x ∂μ := by
  let b := Module.finBasis ℝ E
  let c (i : Fin (finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let hc (i : Fin (finrank ℝ E)) := (c i).contDiff.comp_contDiffOn hV
  let fV (i : Fin (finrank ℝ E)) := localScalarMultiplierCLM (hc i) f
  let δ (i : Fin (finrank ℝ E)) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
    TestFunction.lineDerivCLM ℝ (b i)
  have hpart (i : Fin (finrank ℝ E)) :
      ∫ x, δ i (fV i) x * g x ∂μ = -(∫ x, fV i x * δ i g x ∂μ) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := b i)
      (by simpa only [δ, lineDerivCLM_smoothTest_apply] using
        integrable_mul_tests (μ := μ) (δ i (fV i)) g)
      (by simpa only [δ, lineDerivCLM_smoothTest_apply] using
        integrable_mul_tests (μ := μ) (fV i) (δ i g))
      (integrable_mul_tests (μ := μ) (fV i) g)
      (fun x _ ↦ (fV i).contDiff.differentiable (by simp) x)
      (fun x _ ↦ g.contDiff.differentiable (by simp) x)
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
    simpa only [δ, lineDerivCLM_smoothTest_apply] using h
  calc
    _ = -(∑ i, ∫ x, δ i (fV i) x * g x ∂μ) := by
      rw [vectorFieldDivergenceTest_eq_neg_sum_lineDeriv hV f]
      simp only [neg_apply, sum_test_apply, neg_mul, Finset.sum_mul, integral_neg]
      congr 1
      exact integral_finsetSum _ fun i _ ↦ integrable_mul_tests (μ := μ) (δ i (fV i)) g
    _ = ∑ i, ∫ x, fV i x * δ i g x ∂μ := by
      simp only [hpart, Finset.sum_neg_distrib, neg_neg]
    _ = _ := by
      rw [← integral_finsetSum _ fun i _ ↦ integrable_mul_tests (μ := μ) (fV i) (δ i g)]
      congr with x
      simp only [fV, localScalarMultiplierCLM_apply, δ, lineDerivCLM_smoothTest_apply,
        smoothRealVectorFieldTestCLM_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
      exact congrArg (fderiv ℝ g x) (b.sum_repr (V x))

end Langlands.HarmonicAnalysis
