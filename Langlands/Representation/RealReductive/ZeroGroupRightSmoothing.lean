import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.ZeroGroupLeftSmoothing

/-! # Right convolution by a smooth kernel on the norm-one group -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "ι" => R.zeroGroupToAlgebra

/-- Right convolution with the inverse of the restricted kernel. -/
def rightKernelSmoothing (μ : Measure R.zeroGroup) (ψ : A → ℝ)
    (f : R.zeroGroup → ℝ) (g : R.zeroGroup) : ℝ :=
  R.leftKernelSmoothing μ ψ (f ∘ Inv.inv) g⁻¹

theorem rightKernelSmoothing_eq_integral (μ : Measure R.zeroGroup)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] (ψ : A → ℝ) (f : R.zeroGroup → ℝ)
    (g : R.zeroGroup) :
    R.rightKernelSmoothing μ ψ f g = ∫ y, ψ (ι y) * f (g * y) ∂μ := by
  simp [rightKernelSmoothing, R.leftKernelSmoothing_eq_integral, mul_inv_rev]

theorem hasCompactSupport_rightKernelSmoothing (μ : Measure R.zeroGroup)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] {ψ : A → ℝ} {f : R.zeroGroup → ℝ}
    (hψ : HasCompactSupport (ψ ∘ ι)) (hf : HasCompactSupport f) :
    HasCompactSupport (R.rightKernelSmoothing μ ψ f) := by
  have h := R.hasCompactSupport_leftKernelSmoothing μ hψ (hf.comp_homeomorph (Homeomorph.inv _))
  exact h.comp_homeomorph (Homeomorph.inv _)

theorem continuous_rightKernelSmoothing (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ]
    {ψ : A → ℝ} (hψ : ContDiff ℝ ∞ ψ) {f : R.zeroGroup → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Continuous (R.rightKernelSmoothing μ ψ f) :=
  (R.continuous_leftKernelSmoothing μ hψ (hf.comp continuous_inv)
    (hfc.comp_homeomorph (Homeomorph.inv _))).comp continuous_inv

/-- Inversion preserves smoothness in the norm-one exponential charts. -/
theorem isSmoothOnZeroGroup_comp_inv (hI : R.IsInnerType) {f : R.zeroGroup → ℂ}
    (hf : R.IsSmoothOnZeroGroup f) : R.IsSmoothOnZeroGroup (f ∘ Inv.inv) := by
  intro g
  let S := R.zeroReductive hI
  let T : R.zeroGroupLieAlgebra →L[ℝ] R.zeroGroupLieAlgebra :=
    (S.adjoint g).toLinearMap.toContinuousLinearMap
  have hEq :
      (fun X : R.zeroGroupLieAlgebra => (f ∘ Inv.inv) (g * R.zeroGroupExp X)) =
        (fun X : R.zeroGroupLieAlgebra => f (g⁻¹ * R.zeroGroupExp X)) ∘ (fun X => T (-X)) := by
    funext X
    change f ((g * S.exp X)⁻¹) = f (g⁻¹ * S.exp (S.adjoint g (-X)))
    have hAdj : S.exp (S.adjoint g (-X)) = g * S.exp (-X) * g⁻¹ :=
      S.exp_adjoint_eq g (-X)
    have hNeg : S.exp (-X) = (S.exp X)⁻¹ := S.exp_neg X
    rw [hAdj, hNeg, mul_inv_rev]
    congr 1
    group
  rw [hEq]
  have hOuter : ContDiffAt ℝ ∞ (fun X => f (g⁻¹ * R.zeroGroupExp X)) (T (-(0 : R.zeroGroupLieAlgebra))) := by
    simpa using hf g⁻¹
  exact hOuter.comp 0 (T.contDiff.comp contDiff_neg).contDiffAt

theorem isSmoothOnZeroGroup_rightKernelSmoothing (hI : R.IsInnerType) (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] {ψ : A → ℝ} (hψ : ContDiff ℝ ∞ ψ) {f : R.zeroGroup → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    R.IsSmoothOnZeroGroup (fun g => (R.rightKernelSmoothing μ ψ f g : ℂ)) :=
  R.isSmoothOnZeroGroup_comp_inv hI
    (R.isSmoothOnZeroGroup_leftKernelSmoothing hI μ hψ (hf.comp continuous_inv)
      (hfc.comp_homeomorph (Homeomorph.inv _)))

/-- Left invariant differentiation of the right convolution acts on its kernel with
negated direction. -/
theorem leftInvariantDerivative_rightKernelSmoothing (hI : R.IsInnerType) (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (X : R.zeroGroupLieAlgebra) {ψ : A → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    R.leftInvariantDerivative X (fun g => (R.rightKernelSmoothing μ ψ f g : ℂ)) =
      fun g => (R.rightKernelSmoothing μ (leftKernelDerivative (-(X : A)) ψ) f g : ℂ) := by
  funext g
  have h := congrFun (R.rightInvariantDerivative_leftKernelSmoothing hI μ (-X) hψ
    (hf.comp continuous_inv) (hfc.comp_homeomorph (Homeomorph.inv _))) g⁻¹
  change deriv (fun t : ℝ =>
    (R.leftKernelSmoothing μ ψ (f ∘ Inv.inv) (g * R.zeroGroupExp (t • X))⁻¹ : ℂ)) 0 = _
  have he (t : ℝ) : (g * R.zeroGroupExp (t • X))⁻¹ = R.zeroGroupExp (t • -X) * g⁻¹ := by
    change (g * (R.zeroReductive hI).exp (t • X))⁻¹ = (R.zeroReductive hI).exp (t • -X) * g⁻¹
    rw [mul_inv_rev, smul_neg]
    exact congrArg (· * g⁻¹) ((R.zeroReductive hI).exp_neg (t • X)).symm
  simp only [he]
  simpa only [rightInvariantDerivative, rightKernelSmoothing, Function.comp_def,
    Submodule.coe_neg] using h

/-- Averaging on the left commutes with averaging on the right. -/
theorem leftKernelSmoothing_rightKernelSmoothing_comm (μ : Measure R.zeroGroup)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] [IsFiniteMeasureOnCompacts μ]
    {φ ψ : A → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφc : HasCompactSupport (φ ∘ ι)) (hψc : HasCompactSupport (ψ ∘ ι))
    {f : R.zeroGroup → ℝ} (hf : Continuous f) :
    R.leftKernelSmoothing μ φ (R.rightKernelSmoothing μ ψ f) =
      R.rightKernelSmoothing μ ψ (R.leftKernelSmoothing μ φ f) := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  funext g
  let F (p : R.zeroGroup × R.zeroGroup) := φ (ι p.1) * ψ (ι p.2) * f (p.1⁻¹ * g * p.2)
  have hF : Continuous F :=
    (((hφ.comp R.continuous_zeroGroupToAlgebra).comp continuous_fst).mul
      ((hψ.comp R.continuous_zeroGroupToAlgebra).comp continuous_snd)).mul
      (hf.comp ((continuous_fst.inv.mul continuous_const).mul continuous_snd))
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro (hφc.prod hψc) fun p hp => ?_
    by_contra hn
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    exact hp ⟨subset_tsupport (φ ∘ ι) h₁, subset_tsupport (ψ ∘ ι) h₂⟩
  calc
    R.leftKernelSmoothing μ φ (R.rightKernelSmoothing μ ψ f) g =
        ∫ y, ∫ z, F (y, z) ∂μ ∂μ := by
      simp only [R.leftKernelSmoothing_eq_integral, R.rightKernelSmoothing_eq_integral,
        F, integral_const_mul, mul_assoc]
    _ = ∫ z, ∫ y, F (y, z) ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hF hFc
    _ = R.rightKernelSmoothing μ ψ (R.leftKernelSmoothing μ φ f) g := by
      simp only [R.leftKernelSmoothing_eq_integral, R.rightKernelSmoothing_eq_integral]
      apply integral_congr_ae (ae_of_all μ fun z => ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all μ fun y => ?_)
      simp only [F, mul_assoc]
      ring

end Langlands.RealReductive.RealReductiveGroup
