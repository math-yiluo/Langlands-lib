import Langlands.Analysis.BilinFormLaplacian
import Langlands.HarmonicAnalysis.Distribution.VectorFieldDivergencePairing
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # The constant-coefficient quadratic test operator in a moving basis -/

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Analysis

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
private theorem sum_test_apply (f : ι → 𝓓(Ω, ℝ)) (x : E) :
    (∑ i, f i) x = ∑ i, f i x := by
  change (FunLike.coeAddMonoidHom 𝓓(Ω, ℝ) E ℝ (∑ i, f i)) x = _
  rw [map_sum, Finset.sum_apply]
  rfl

private theorem vectorFieldDivergenceTest_const (u : E) (f : 𝓓(Ω, ℝ)) :
    vectorFieldDivergenceTest (contDiffOn_const (c := u)) f =
      -TestFunction.lineDerivCLM ℝ u f := by
  ext x
  rw [vectorFieldDivergenceTest_apply, neg_apply, lineDerivCLM_smoothTest_apply]
  simp [vectorFieldDivergence]

/-- The constant-coefficient quadratic operator on smooth compactly supported tests. -/
def bilinFormLaplacianTestCLM (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (b : Basis ι ℝ E) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  ∑ i, (TestFunction.lineDerivCLM ℝ (n := ⊤) (b i)).comp
    (TestFunction.lineDerivCLM ℝ (B.dualBasis hB b i))

private theorem fderiv_smoothRealVectorFieldTestCLM_apply
    {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) (g : 𝓓(Ω, ℝ)) {x : E} (hx : x ∈ Ω) (u : E) :
    fderiv ℝ (smoothRealVectorFieldTestCLM hV g) x u =
      fderiv ℝ (fderiv ℝ g) x u (V x) + fderiv ℝ g x (fderiv ℝ V x u) := by
  have hg := (g.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hV' := (hV.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcoe : (smoothRealVectorFieldTestCLM hV g : E → ℝ) = fun y ↦ fderiv ℝ g y (V y) :=
    funext (smoothRealVectorFieldTestCLM_apply hV g)
  rw [hcoe, (hg.hasFDerivAt.clm_apply hV'.hasFDerivAt).fderiv]
  simp [add_comm]

omit [FiniteDimensional ℝ E] in
/-- The quadratic operator on tests agrees pointwise with the Hessian contraction. -/
theorem bilinFormLaplacianTestCLM_apply (B : LinearMap.BilinForm ℝ E)
    (hB : B.Nondegenerate) (b : Basis ι ℝ E) (f : 𝓓(Ω, ℝ)) (x : E) :
    bilinFormLaplacianTestCLM B hB b f x = bilinFormLaplacian B hB b f x := by
  let d := B.dualBasis hB b
  simp only [bilinFormLaplacianTestCLM, sum_apply,
    ContinuousLinearMap.comp_apply, bilinFormLaplacian, iteratedFDeriv_two_apply,
    Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  apply Finset.sum_congr rfl
  intro i _
  have hcoe : (TestFunction.lineDerivCLM ℝ (d i) f : E → ℝ) =
      fun y ↦ fderiv ℝ f y (d i) := funext (lineDerivCLM_smoothTest_apply (d i) f)
  rw [lineDerivCLM_smoothTest_apply, hcoe]
  let eval := ContinuousLinearMap.apply ℝ ℝ (d i)
  have h := (f.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (eval ∘ fderiv ℝ f) x (b i) = _
  rw [(eval.hasFDerivAt.comp x h.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  exact (f.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)) (b i) (d i)

section Pairing

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem integrable_mul_tests (f g : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * g x) μ :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

omit [FiniteDimensional ℝ E] in
private theorem test_eq_of_integral_mul {f g : 𝓓(Ω, ℝ)}
    (heq : ∀ h : 𝓓(Ω, ℝ), ∫ x, f x * h x ∂μ = ∫ x, g x * h x ∂μ) :
    f = g := by
  let h := f - g
  have hzero : ∫ x, h x * h x ∂μ = 0 := by
    simp only [show ∀ x, h x * h x = f x * h x - g x * h x from
      fun x ↦ by simp only [h, sub_apply, sub_mul]]
    rw [integral_sub (integrable_mul_tests f h) (integrable_mul_tests g h), heq h, sub_self]
  ext x
  by_contra hx
  have hne : h x * h x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hx)
  have hpos := integral_pos_of_integrable_nonneg_nonzero (h.continuous.mul h.continuous)
    (integrable_mul_tests (μ := μ) h h) (fun y ↦ mul_self_nonneg (h y)) hne
  exact hpos.ne' hzero

omit [DecidableEq ι] in
private theorem integral_sum_divergence_comp_mul {V W : ι → E → E}
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) Ω) (hW : ∀ i, ContDiffOn ℝ ∞ (W i) Ω)
    (f g : 𝓓(Ω, ℝ)) :
    ∫ x, (∑ i, vectorFieldDivergenceTest (hW i) (vectorFieldDivergenceTest (hV i) f)) x * g x ∂μ =
      ∫ x, f x * (∑ i, smoothRealVectorFieldTestCLM (hV i)
        (smoothRealVectorFieldTestCLM (hW i) g)) x ∂μ := by
  simp only [sum_test_apply, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_mul_tests (μ := μ)
    (vectorFieldDivergenceTest (hW i) (vectorFieldDivergenceTest (hV i) f)) g),
    integral_finsetSum _ (fun i _ ↦ integrable_mul_tests (μ := μ) f
      (smoothRealVectorFieldTestCLM (hV i) (smoothRealVectorFieldTestCLM (hW i) g)))]
  simp only [integral_vectorFieldDivergenceTest_mul]

end Pairing

/-- In a smoothly moving basis preserving the form, the transposed quadratic operator
is a sum of compositions of divergence-corrected derivatives with the derivative of
the basis subtracted. -/
theorem bilinFormLaplacianTestCLM_eq_movingBasis
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    {V W : ι → E → E} (hV : ∀ i, ContDiffOn ℝ ∞ (V i) Ω)
    (hW : ∀ i, ContDiffOn ℝ ∞ (W i) Ω) (A : E → E ≃ₗ[ℝ] E)
    (hA : ∀ x ∈ Ω, ∀ u v, B (A x u) (A x v) = B u v)
    (hVA : ∀ x ∈ Ω, ∀ i, V i x = A x (B.dualBasis hB b i))
    (hWA : ∀ x ∈ Ω, ∀ i, W i x = A x (b i)) :
    let C (x : E) := ∑ i, fderiv ℝ (W i) x (V i x)
    let hC : ContDiffOn ℝ ∞ C Ω := ContDiffOn.sum fun i _ ↦
      ((hW i).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply (hV i)
    bilinFormLaplacianTestCLM B hB b =
      (∑ i, (vectorFieldDivergenceTest (hW i)).comp (vectorFieldDivergenceTest (hV i))) -
        vectorFieldDivergenceTest hC := by
  intro C hC
  apply ContinuousLinearMap.ext
  intro f
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := b.addHaar
  apply test_eq_of_integral_mul (μ := μ)
  intro g
  let d := B.dualBasis hB b
  let hb (i : ι) : ContDiffOn ℝ ∞ (fun _ : E ↦ b i) Ω := contDiffOn_const
  let hd (i : ι) : ContDiffOn ℝ ∞ (fun _ : E ↦ d i) Ω := contDiffOn_const
  have hbase :
      bilinFormLaplacianTestCLM B hB b f =
        ∑ i, vectorFieldDivergenceTest (hb i) (vectorFieldDivergenceTest (hd i) f) := by
    simp only [bilinFormLaplacianTestCLM, sum_apply,
      ContinuousLinearMap.comp_apply, vectorFieldDivergenceTest_const, map_neg, neg_neg, d]
  have hforward {x : E} (hx : x ∈ Ω) :
      (∑ i, smoothRealVectorFieldTestCLM (hV i) (smoothRealVectorFieldTestCLM (hW i) g)) x -
          smoothRealVectorFieldTestCLM hC g x = bilinFormLaplacian B hB b g x := by
    let c := b.map (A x)
    have hdual (i : ι) : B.dualBasis hB c i = V i x := by
      rw [hVA x hx]
      apply (B.toDual hB).injective
      apply DFunLike.ext
      intro z
      obtain ⟨y, rfl⟩ := (A x).surjective z
      change B (B.dualBasis hB c i) (A x y) = B (A x (B.dualBasis hB b i)) (A x y)
      rw [hA x hx, bilinForm_dualBasis_apply_eq_repr, bilinForm_dualBasis_apply_eq_repr]
      simp [c]
    have hc (i : ι) : c i = W i x := (hWA x hx i).symm
    rw [bilinFormLaplacian_basis_independent B hB b c, bilinFormLaplacian]
    simp only [sum_test_apply, smoothRealVectorFieldTestCLM_apply,
      fderiv_smoothRealVectorFieldTestCLM_apply _ _ hx, iteratedFDeriv_two_apply,
      Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last,
      hdual, hc, Finset.sum_add_distrib, C, map_sum, add_sub_cancel_right]
  have hforward_base {x : E} (hx : x ∈ Ω) :
      (∑ i, smoothRealVectorFieldTestCLM (hd i) (smoothRealVectorFieldTestCLM (hb i) g)) x =
        bilinFormLaplacian B hB b g x := by
    simp only [sum_test_apply, smoothRealVectorFieldTestCLM_apply,
      fderiv_smoothRealVectorFieldTestCLM_apply _ _ hx, bilinFormLaplacian,
      iteratedFDeriv_two_apply, Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
      Fin.snoc_last, d]
    simp
  let F := ∑ i, vectorFieldDivergenceTest (hW i) (vectorFieldDivergenceTest (hV i) f)
  let G := ∑ i, smoothRealVectorFieldTestCLM (hV i) (smoothRealVectorFieldTestCLM (hW i) g)
  have hr :
      ((∑ i, (vectorFieldDivergenceTest (hW i)).comp (vectorFieldDivergenceTest (hV i))) -
          vectorFieldDivergenceTest hC) f = F - vectorFieldDivergenceTest hC f := by
    simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply, F]
  rw [hbase, integral_sum_divergence_comp_mul hd hb, hr]
  simp only [sub_apply, sub_mul]
  rw [integral_sub (integrable_mul_tests (μ := μ) F g)
      (integrable_mul_tests (μ := μ) (vectorFieldDivergenceTest hC f) g),
    integral_sum_divergence_comp_mul hV hW, integral_vectorFieldDivergenceTest_mul]
  rw [← integral_sub (integrable_mul_tests (μ := μ) f G)
    (integrable_mul_tests (μ := μ) f (smoothRealVectorFieldTestCLM hC g))]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_sub]
  by_cases hx : x ∈ Ω
  · rw [hforward hx, hforward_base hx]
  · simp [f.zero_on_compl hx]

end Langlands.HarmonicAnalysis
