import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.SchwartzCompactFamilies
import Langlands.Representation.RealReductive.RegularHaar
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Mathlib.Analysis.Complex.RealDeriv

/-! # Left convolution by a smooth kernel on the norm-one group -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Analysis Langlands.LinearLieGroup MeasureTheory NormedSpace Set
open scoped ContDiff Langlands.RealReductive Pointwise Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The norm-one group embedded multiplicatively in the ambient real algebra. -/
def zeroGroupToAlgebra : R.zeroGroup →* A :=
  (Units.coeHom A).comp R.zeroGroupToUnits

theorem continuous_zeroGroupToAlgebra : Continuous R.zeroGroupToAlgebra :=
  Units.continuous_val.comp R.isClosedEmbedding_zeroGroupToUnits.continuous

theorem zeroGroupToAlgebra_exp (hI : R.IsInnerType) (X : R.zeroGroupLieAlgebra) :
    R.zeroGroupToAlgebra (R.zeroGroupExp X) = NormedSpace.exp (X : A) :=
  (R.zeroReductive hI).coe_toUnits_exp X

local notation "ι" => R.zeroGroupToAlgebra

/-- Convolution with a left kernel given by restriction from the ambient algebra. -/
def leftKernelSmoothing (μ : Measure R.zeroGroup) (φ : A → ℝ)
    (f : R.zeroGroup → ℝ) (g : R.zeroGroup) : ℝ :=
  ∫ z, f z * φ (ι g * ι z⁻¹) ∂μ

theorem leftKernelSmoothing_eq_integral (μ : Measure R.zeroGroup)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] (φ : A → ℝ) (f : R.zeroGroup → ℝ)
    (g : R.zeroGroup) :
    R.leftKernelSmoothing μ φ f g = ∫ y, φ (ι y) * f (y⁻¹ * g) ∂μ := by
  let F (z : R.zeroGroup) := f z * φ (ι g * ι z⁻¹)
  have hChange : (∫ y, F (y⁻¹ * g) ∂μ) = ∫ z, F z ∂μ :=
    (integral_inv_eq_self (fun y => F (y * g)) μ).trans (integral_mul_right_eq_self F g)
  change (∫ z, F z ∂μ) = _
  rw [← hChange]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [F, ← map_mul, mul_inv_rev, mul_comm]

/-- Left convolution has support in the product of the supports of the restricted
kernel and the input function. -/
theorem hasCompactSupport_leftKernelSmoothing (μ : Measure R.zeroGroup)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] {φ : A → ℝ} {f : R.zeroGroup → ℝ}
    (hφ : HasCompactSupport (φ ∘ ι)) (hf : HasCompactSupport f) :
    HasCompactSupport (R.leftKernelSmoothing μ φ f) := by
  let := R.t2Space
  refine HasCompactSupport.intro (hφ.mul hf) fun g hg => ?_
  rw [R.leftKernelSmoothing_eq_integral]
  have hzero (y : R.zeroGroup) : φ (ι y) * f (y⁻¹ * g) = 0 := by
    by_contra hn
    exact hg ⟨y, subset_tsupport (φ ∘ ι) (left_ne_zero_of_mul hn),
      y⁻¹ * g, subset_tsupport f (right_ne_zero_of_mul hn), by group⟩
  simp [hzero]

private theorem smoothCompactFamily_leftKernel {φ : A → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    SmoothCompactFamily (fun (z : R.zeroGroup) (a : A) => f z * φ (a * ι z⁻¹)) := by
  have hSmooth (z : R.zeroGroup) : ContDiff ℝ ∞ (fun a : A => φ (a * ι z⁻¹)) :=
    hφ.comp (contDiff_id.mul contDiff_const)
  refine ⟨fun z => contDiff_const.mul (hSmooth z), fun n => ?_,
    ⟨tsupport f, hfc, fun z hz a => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]⟩⟩
  have hG : ContDiff ℝ ∞ (fun p : A × A => φ (p.2 * p.1)) :=
    hφ.comp (contDiff_snd.mul contDiff_fst)
  have hD : Continuous (fun p : R.zeroGroup × A =>
      iteratedFDeriv ℝ n (fun a => φ (a * ι p.1⁻¹)) p.2) :=
    (SchwartzCompactFamilies.contDiff_iteratedFDeriv_slice hG n).continuous.comp
      ((R.continuous_zeroGroupToAlgebra.comp (continuous_inv.comp continuous_fst)).prodMk
        continuous_snd)
  have hEq (p : R.zeroGroup × A) :
      iteratedFDeriv ℝ n (fun a => f p.1 * φ (a * ι p.1⁻¹)) p.2 =
        f p.1 • iteratedFDeriv ℝ n (fun a => φ (a * ι p.1⁻¹)) p.2 :=
    iteratedFDeriv_const_smul_apply' (a := f p.1) ((hSmooth p.1).contDiffAt.of_le (by simp))
  simp only [hEq]
  exact (hf.comp continuous_fst).smul hD

private theorem contDiff_leftKernelAmbient (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ]
    {φ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : R.zeroGroup → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun a : A => ∫ z, f z * φ (a * ι z⁻¹) ∂μ) := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  exact contDiff_integral_family (μ := μ) (R.smoothCompactFamily_leftKernel hφ hf hfc)

theorem continuous_leftKernelSmoothing (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ]
    {φ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : R.zeroGroup → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Continuous (R.leftKernelSmoothing μ φ f) :=
  (R.contDiff_leftKernelAmbient μ hφ hf hfc).continuous.comp R.continuous_zeroGroupToAlgebra

theorem isSmoothOnZeroGroup_leftKernelSmoothing (hI : R.IsInnerType) (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] {φ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : R.zeroGroup → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    R.IsSmoothOnZeroGroup (fun g => (R.leftKernelSmoothing μ φ f g : ℂ)) := by
  intro g
  have hAmbientExp : ContDiff ℝ ∞ (NormedSpace.exp : A → A) := by
    apply AnalyticOnNhd.contDiff
    intro a _
    exact NormedSpace.exp_analytic (𝕂 := ℝ) a
  have hExp : ContDiff ℝ ∞ (fun X : R.zeroGroupLieAlgebra => ι (g * R.zeroGroupExp X)) := by
    simp only [map_mul, R.zeroGroupToAlgebra_exp hI]
    exact contDiff_const.mul (hAmbientExp.comp R.zeroGroupLieAlgebra.subtypeL.contDiff)
  exact (Complex.ofRealCLM.contDiff.comp ((R.contDiff_leftKernelAmbient μ hφ hf hfc).comp
    hExp)).contDiffAt

/-- The ambient kernel derivative corresponding to left multiplication by the
exponential of a direction `X`. -/
def leftKernelDerivative (X : A) (φ : A → ℝ) (a : A) : ℝ :=
  fderiv ℝ φ a (X * a)

theorem contDiff_leftKernelDerivative {φ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) (X : A) :
    ContDiff ℝ ∞ (leftKernelDerivative X φ) :=
  (contDiff_infty_iff_fderiv.mp hφ).2.clm_apply (contDiff_const.mul contDiff_id)

theorem tsupport_leftKernelDerivative_subset (X : A) (φ : A → ℝ) :
    tsupport (leftKernelDerivative X φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro a ha
  by_contra hn
  exact ha (by simp [leftKernelDerivative, fderiv_of_notMem_tsupport ℝ hn])

private theorem hasDerivAt_leftKernel_path (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (X : R.zeroGroupLieAlgebra) {φ : A → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (g : R.zeroGroup) :
    HasDerivAt
      (fun t : ℝ => ∫ z, f z * φ (NormedSpace.exp (t • (X : A)) * (ι g * ι z⁻¹)) ∂μ)
      (R.leftKernelSmoothing μ (leftKernelDerivative (X : A) φ) f g) 0 := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let F (z : R.zeroGroup) (a : A) := f z * φ (a * ι z⁻¹)
  let J (a : A) := ∫ z, F z a ∂μ
  let V : A := (X : A) * ι g
  have hF : SmoothCompactFamily F := R.smoothCompactFamily_leftKernel hφ hf hfc
  have hi : Integrable (fun z => iteratedFDeriv ℝ 1 (F z) (ι g)) μ :=
    integrable_family_of_compact μ (hF.continuous_iteratedFDeriv 1) hfc
      (fun z hz a => by simp [F, image_eq_zero_of_notMem_tsupport hz]) (ι g)
  have hDiffIntegral : fderiv ℝ J (ι g) V =
      ∫ z, fderiv ℝ (F z) (ι g) V ∂μ := by
    have h := congrFun (iteratedFDeriv_integral_family (μ := μ) hF 1) (ι g)
    have h' := congrArg (fun L : A [×1]→L[ℝ] ℝ => L (fun _ => V)) h
    rw [ContinuousMultilinearMap.integral_apply hi] at h'
    simpa only [J, iteratedFDeriv_one_apply] using h'
  have hVal (z : R.zeroGroup) :
      fderiv ℝ (F z) (ι g) V =
        f z * leftKernelDerivative (X : A) φ (ι g * ι z⁻¹) := by
    let M : A →L[ℝ] A := ContinuousLinearMap.mulLeftRight ℝ A 1 (ι z⁻¹)
    have hM (a : A) : M a = a * ι z⁻¹ := by simp [M]
    have hφ' := (hφ.differentiable (by simp)).differentiableAt
      (x := M (ι g)) |>.hasFDerivAt
    have h := (hφ'.comp (ι g) M.hasFDerivAt).const_smul (f z)
    have he : F z = f z • (φ ∘ M) := by
      funext a
      simp [F, hM, smul_eq_mul]
    rw [he, h.fderiv]
    simp [hM, V, leftKernelDerivative, mul_assoc, smul_eq_mul]
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : A)) * ι g) V 0 := by
    simpa only [V, zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasDerivAt_exp_smul_const' (X : A) (0 : ℝ)).mul_const (ι g)
  have hJ : ContDiff ℝ ∞ J := R.contDiff_leftKernelAmbient μ hφ hf hfc
  have h := (hJ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [show NormedSpace.exp ((0 : ℝ) • (X : A)) * ι g = ι g by simp,
    hDiffIntegral] at h
  simp_rw [hVal] at h
  simpa only [J, F, Function.comp_def, leftKernelSmoothing, mul_assoc] using h

/-- Right invariant differentiation of the convolution acts on the left kernel. -/
theorem rightInvariantDerivative_leftKernelSmoothing (hI : R.IsInnerType) (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (X : R.zeroGroupLieAlgebra) {φ : A → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    R.rightInvariantDerivative X (fun g => (R.leftKernelSmoothing μ φ f g : ℂ)) =
      fun g => (R.leftKernelSmoothing μ (leftKernelDerivative (X : A) φ) f g : ℂ) := by
  funext g
  have hVal :
      (fun t : ℝ => R.leftKernelSmoothing μ φ f (R.zeroGroupExp (t • X) * g)) =
      (fun t : ℝ => ∫ z, f z * φ (NormedSpace.exp (t • (X : A)) * (ι g * ι z⁻¹)) ∂μ) := by
    funext t
    simp only [leftKernelSmoothing, map_mul, R.zeroGroupToAlgebra_exp hI,
      Submodule.coe_smul, mul_assoc]
  change deriv (fun t : ℝ =>
    ((fun s : ℝ => R.leftKernelSmoothing μ φ f (R.zeroGroupExp (s • X) * g)) t : ℂ)) 0 = _
  rw [hVal]
  exact (R.hasDerivAt_leftKernel_path μ X hφ hf hfc g).ofReal_comp.deriv

end Langlands.RealReductive.RealReductiveGroup
