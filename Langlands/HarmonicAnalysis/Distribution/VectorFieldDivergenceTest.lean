import Langlands.Analysis.SmoothLinearDeterminant
import Langlands.HarmonicAnalysis.Distribution.WeightedVectorField

/-!
# Distributional vector-field derivatives

Differentiation of distributions relative to a constant density is tested
by the negative field derivative with the divergence correction.
-/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- Divergence relative to a constant density on a finite-dimensional real
vector space. -/
def vectorFieldDivergence (V : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap

theorem contDiffOn_vectorFieldDivergence {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) :
    ContDiffOn ℝ ∞ (vectorFieldDivergence V) Ω :=
  (Langlands.Analysis.continuousEndomorphismTrace E).contDiff.comp_contDiffOn
    (hV.fderiv_of_isOpen Ω.isOpen (by simp))

/-- The derivative of real tests in a smooth vector field is continuous in
the test-function topology. -/
def smoothRealVectorFieldTestCLM {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  let b := Module.finBasis ℝ E
  ∑ i, (localScalarMultiplierCLM
    ((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hV)).comp
      (TestFunction.lineDerivCLM ℝ (b i))

@[simp]
theorem smoothRealVectorFieldTestCLM_apply {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω)
    (f : 𝓓(Ω, ℝ)) (x : E) :
    smoothRealVectorFieldTestCLM hV f x = fderiv ℝ f x (V x) := by
  classical
  let b := Module.finBasis ℝ E
  have hl (v : E) : (TestFunction.lineDerivCLM ℝ v f : 𝓓(Ω, ℝ)) x =
      fderiv ℝ f x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM]
    rw [TestFunction.fderivCLM_apply_of_le _ (by simp)]
  simp only [smoothRealVectorFieldTestCLM, sum_apply,
    ContinuousLinearMap.comp_apply, localScalarMultiplierCLM_apply, hl,
    LinearMap.coe_toContinuousLinearMap', Function.comp_apply]
  trans ∑ i, fderiv ℝ f x ((b.coord i (V x)) • b i)
  · simp only [map_smul, smul_eq_mul, mul_comm]
    rfl
  · rw [← map_sum]
    exact congrArg (fderiv ℝ f x) (b.sum_repr (V x))

/-- The operator on tests dual to distributional differentiation in `V`.
Its value is `-Vf - div(V) f`. -/
def vectorFieldDivergenceTest {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  -(smoothRealVectorFieldTestCLM hV +
    localScalarMultiplierCLM (contDiffOn_vectorFieldDivergence hV))

@[simp]
theorem vectorFieldDivergenceTest_apply {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω)
    (f : 𝓓(Ω, ℝ)) (x : E) :
    vectorFieldDivergenceTest hV f x =
      -(fderiv ℝ f x (V x) + f x * vectorFieldDivergence V x) := by
  change -(smoothRealVectorFieldTestCLM hV f x +
    localScalarMultiplierCLM (contDiffOn_vectorFieldDivergence hV) f x) = _
  rw [smoothRealVectorFieldTestCLM_apply, localScalarMultiplierCLM_apply]

theorem tsupport_vectorFieldDivergenceTest_subset {V : E → E} (hV : ContDiffOn ℝ ∞ V Ω)
    (f : 𝓓(Ω, ℝ)) : tsupport (vectorFieldDivergenceTest hV f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  have hf : f x = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hx (by simp [hf, fderiv_of_notMem_tsupport ℝ hn])

theorem vectorFieldDivergenceTest_sub {V W : E → E}
    (hV : ContDiffOn ℝ ∞ V Ω) (hW : ContDiffOn ℝ ∞ W Ω) :
    vectorFieldDivergenceTest (hV.sub hW) =
      vectorFieldDivergenceTest hV - vectorFieldDivergenceTest hW := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  change vectorFieldDivergenceTest (V := V - W) (hV.sub hW) f x =
    vectorFieldDivergenceTest hV f x - vectorFieldDivergenceTest hW f x
  by_cases hx : x ∈ Ω
  · have hdV := ((hV.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hdW := ((hW.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hdiv : vectorFieldDivergence (V - W) x =
        vectorFieldDivergence V x - vectorFieldDivergence W x := by
      unfold vectorFieldDivergence
      rw [(hdV.sub hdW).fderiv, ContinuousLinearMap.toLinearMap_sub, map_sub]
    simp only [vectorFieldDivergenceTest_apply, hdiv, Pi.sub_apply, map_sub]
    ring
  · rw [(vectorFieldDivergenceTest (hV.sub hW) f).zero_on_compl hx,
      (vectorFieldDivergenceTest hV f).zero_on_compl hx,
      (vectorFieldDivergenceTest hW f).zero_on_compl hx]
    change (0 : ℝ) = 0 - 0
    rw [sub_zero]

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A distribution annihilated by divergence-corrected derivatives in a
family of fields is annihilated by the derivative in any smooth linear
combination of those fields. -/
theorem eval_vectorFieldDivergenceTest_eq_zero_of_weighted
    {V : ι → E → E} {β : ι → E → ℝ} {W : E → E}
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) Ω) (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) (hW_eq : ∀ x ∈ Ω, W x = ∑ i, β i x • V i x)
    (T : 𝓓'(Ω, F)) (hT : ∀ i (f : 𝓓(Ω, ℝ)), T (vectorFieldDivergenceTest (hV i) f) = 0)
    (f : 𝓓(Ω, ℝ)) :
    T (vectorFieldDivergenceTest hW f) = 0 := by
  let g (i : ι) := localScalarMultiplierCLM (hβ i) f
  have hsum : (∑ i, vectorFieldDivergenceTest (hV i) (g i)) =
      vectorFieldDivergenceTest hW f := by
    ext x
    change (FunLike.coeAddMonoidHom 𝓓(Ω, ℝ) E ℝ
      (∑ i, vectorFieldDivergenceTest (hV i) (g i))) x = _
    rw [map_sum, Finset.sum_apply]
    change (∑ i, vectorFieldDivergenceTest (hV i) (g i) x) = vectorFieldDivergenceTest hW f x
    by_cases hx : x ∈ Ω
    · have hdiv : vectorFieldDivergence W x =
          (∑ i, β i x * vectorFieldDivergence (V i) x) + fieldWeightDerivative V β x := by
        unfold vectorFieldDivergence
        rw [trace_fderiv_weightedVectorField hV hβ hW_eq hx]
        have hD (i : ι) : HasFDerivAt (fun y => β i x • V i y)
            (β i x • fderiv ℝ (V i) x) x :=
          (((hV i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt.const_smul (β i x)
        rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hD i).fderiv,
          ContinuousLinearMap.toLinearMap_sum, map_sum]
        simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
      have hd (i : ι) :
          fderiv ℝ (g i) x (V i x) =
            f x * fderiv ℝ (β i) x (V i x) + β i x * fderiv ℝ f x (V i x) := by
        change fderiv ℝ ((f : E → ℝ) * β i) x (V i x) = _
        have hf := (f.contDiff.differentiable (by simp) x).hasFDerivAt
        have hβ' := (((hβ i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        rw [(hf.mul hβ').fderiv]
        simp [smul_eq_mul]
      simp only [vectorFieldDivergenceTest_apply, hW_eq x hx, hd, hdiv, fieldWeightDerivative,
        g, localScalarMultiplierCLM_apply, map_sum, map_smul, smul_eq_mul,
        Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
      ring
    · rw [TestFunction.zero_on_compl _ hx]
      exact Finset.sum_eq_zero fun i _ => (vectorFieldDivergenceTest (hV i) (g i)).zero_on_compl hx
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ => hT i _

end Langlands.HarmonicAnalysis
