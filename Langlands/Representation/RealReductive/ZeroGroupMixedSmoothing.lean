import Langlands.Representation.RealReductive.ZeroGroupRightSmoothing

/-! # Mixed invariant derivatives of two-sided convolution -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The kernel obtained by applying the ambient derivatives in list order. -/
def iteratedLeftKernelDerivative (word : List A) (φ : A → ℝ) : A → ℝ :=
  word.foldr leftKernelDerivative φ

theorem contDiff_iteratedLeftKernelDerivative {φ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) (word : List A) :
    ContDiff ℝ ∞ (iteratedLeftKernelDerivative word φ) := by
  induction word with
  | nil => exact hφ
  | cons X word ih => exact contDiff_leftKernelDerivative ih X

theorem tsupport_iteratedLeftKernelDerivative_subset (word : List A) (φ : A → ℝ) :
    tsupport (iteratedLeftKernelDerivative word φ) ⊆ tsupport φ := by
  induction word with
  | nil => exact Subset.rfl
  | cons X word ih => exact (tsupport_leftKernelDerivative_subset X _).trans ih

local notation "ι" => R.zeroGroupToAlgebra

/-- Smoothing first on the right and then on the left. -/
def twoSidedKernelSmoothing (μ : Measure R.zeroGroup) (φ ψ : A → ℝ)
    (f : R.zeroGroup → ℝ) : R.zeroGroup → ℝ :=
  R.leftKernelSmoothing μ φ (R.rightKernelSmoothing μ ψ f)

variable (μ : Measure R.zeroGroup) [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  [IsFiniteMeasureOnCompacts μ]

omit [IsFiniteMeasureOnCompacts μ] in
theorem hasCompactSupport_twoSidedKernelSmoothing {φ ψ : A → ℝ} {f : R.zeroGroup → ℝ}
    (hφc : HasCompactSupport (φ ∘ ι)) (hψc : HasCompactSupport (ψ ∘ ι))
    (hfc : HasCompactSupport f) : HasCompactSupport (R.twoSidedKernelSmoothing μ φ ψ f) :=
  R.hasCompactSupport_leftKernelSmoothing μ hφc (R.hasCompactSupport_rightKernelSmoothing μ hψc hfc)

theorem continuous_twoSidedKernelSmoothing {φ ψ : A → ℝ} {f : R.zeroGroup → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport (ψ ∘ ι))
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (R.twoSidedKernelSmoothing μ φ ψ f) :=
  R.continuous_leftKernelSmoothing μ hφ (R.continuous_rightKernelSmoothing μ hψ hf hfc)
    (R.hasCompactSupport_rightKernelSmoothing μ hψc hfc)

theorem isSmoothOnZeroGroup_twoSidedKernelSmoothing (hI : R.IsInnerType)
    {φ ψ : A → ℝ} {f : R.zeroGroup → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport (ψ ∘ ι)) (hf : Continuous f) (hfc : HasCompactSupport f) :
    R.IsSmoothOnZeroGroup (fun g => (R.twoSidedKernelSmoothing μ φ ψ f g : ℂ)) :=
  R.isSmoothOnZeroGroup_leftKernelSmoothing hI μ hφ (R.continuous_rightKernelSmoothing μ hψ hf hfc)
    (R.hasCompactSupport_rightKernelSmoothing μ hψc hfc)

omit [IsFiniteMeasureOnCompacts μ] in
theorem twoSidedKernelSmoothing_eq_integral (φ ψ : A → ℝ) (f : R.zeroGroup → ℝ) (g : R.zeroGroup) :
    R.twoSidedKernelSmoothing μ φ ψ f g =
      ∫ y, φ (ι y) * (∫ z, ψ (ι z) * f (y⁻¹ * g * z) ∂μ) ∂μ := by
  simp only [twoSidedKernelSmoothing, R.leftKernelSmoothing_eq_integral, R.rightKernelSmoothing_eq_integral]

/-- Restricted iterated kernels are supported in the preimage of the ambient kernel support. -/
theorem hasCompactSupport_iteratedLeftKernelDerivative (φ : A → ℝ) (word : List A)
    (hφc : IsCompact (ι ⁻¹' tsupport φ)) :
    HasCompactSupport (iteratedLeftKernelDerivative word φ ∘ ι) := by
  let := R.t2Space
  refine HasCompactSupport.intro hφc fun g hg => ?_
  change iteratedLeftKernelDerivative word φ (ι g) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h =>
    hg (tsupport_iteratedLeftKernelDerivative_subset word φ h))

private theorem foldr_rightInvariantDerivative_twoSided (hI : R.IsInnerType)
    (right : List R.zeroGroupLieAlgebra) {φ ψ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport (ψ ∘ ι)) {f : R.zeroGroup → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    right.foldr R.rightInvariantDerivative (fun g => (R.twoSidedKernelSmoothing μ φ ψ f g : ℂ)) =
      fun g => (R.twoSidedKernelSmoothing μ
        (iteratedLeftKernelDerivative (right.map fun X => (X : A)) φ) ψ f g : ℂ) := by
  induction right with
  | nil => rfl
  | cons X right ih =>
    rw [List.foldr_cons, ih]
    exact R.rightInvariantDerivative_leftKernelSmoothing hI μ X (contDiff_iteratedLeftKernelDerivative hφ _)
      (R.continuous_rightKernelSmoothing μ hψ hf hfc) (R.hasCompactSupport_rightKernelSmoothing μ hψc hfc)

private theorem foldr_leftInvariantDerivative_twoSided (hI : R.IsInnerType)
    (left : List R.zeroGroupLieAlgebra) {φ ψ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφc : HasCompactSupport (φ ∘ ι)) (hψc : IsCompact (ι ⁻¹' tsupport ψ))
    {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    left.foldr R.leftInvariantDerivative (fun g => (R.twoSidedKernelSmoothing μ φ ψ f g : ℂ)) =
      fun g => (R.twoSidedKernelSmoothing μ φ
        (iteratedLeftKernelDerivative (left.map fun X => -(X : A)) ψ) f g : ℂ) := by
  induction left with
  | nil => rfl
  | cons X left ih =>
    rw [List.foldr_cons, ih]
    let ψ' := iteratedLeftKernelDerivative (left.map fun X => -(X : A)) ψ
    have hψ' : ContDiff ℝ ∞ ψ' := contDiff_iteratedLeftKernelDerivative hψ _
    have hψ'c : HasCompactSupport (ψ' ∘ ι) := R.hasCompactSupport_iteratedLeftKernelDerivative ψ _ hψc
    have hψ''c : HasCompactSupport (leftKernelDerivative (-(X : A)) ψ' ∘ ι) :=
      R.hasCompactSupport_iteratedLeftKernelDerivative ψ ((-(X : A)) :: _) hψc
    change R.leftInvariantDerivative X (fun g => (R.twoSidedKernelSmoothing μ φ ψ' f g : ℂ)) =
      fun g => (R.twoSidedKernelSmoothing μ φ (leftKernelDerivative (-(X : A)) ψ') f g : ℂ)
    unfold twoSidedKernelSmoothing
    rw [R.leftKernelSmoothing_rightKernelSmoothing_comm μ hφ.continuous hψ'.continuous hφc hψ'c hf,
      R.leftKernelSmoothing_rightKernelSmoothing_comm μ hφ.continuous
        (contDiff_leftKernelDerivative hψ' _).continuous hφc hψ''c hf]
    exact R.leftInvariantDerivative_rightKernelSmoothing hI μ X hψ'
      (R.continuous_leftKernelSmoothing μ hφ hf hfc) (R.hasCompactSupport_leftKernelSmoothing μ hφc hfc)

/-- Each word of invariant derivatives acts on its corresponding kernel. -/
theorem mixedInvariantDerivative_twoSidedKernelSmoothing (hI : R.IsInnerType)
    (left right : List R.zeroGroupLieAlgebra) {φ ψ : A → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφc : IsCompact (ι ⁻¹' tsupport φ)) (hψc : IsCompact (ι ⁻¹' tsupport ψ))
    {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    R.mixedInvariantDerivative left right (fun g => (R.twoSidedKernelSmoothing μ φ ψ f g : ℂ)) =
      fun g => (R.twoSidedKernelSmoothing μ
        (iteratedLeftKernelDerivative (right.map fun X => (X : A)) φ)
        (iteratedLeftKernelDerivative (left.map fun X => -(X : A)) ψ) f g : ℂ) := by
  unfold mixedInvariantDerivative
  rw [R.foldr_rightInvariantDerivative_twoSided μ hI right hφ hψ
    (R.hasCompactSupport_iteratedLeftKernelDerivative ψ [] hψc) hf hfc]
  exact R.foldr_leftInvariantDerivative_twoSided μ hI left (contDiff_iteratedLeftKernelDerivative hφ _) hψ
    (R.hasCompactSupport_iteratedLeftKernelDerivative φ _ hφc) hψc hf hfc

end Langlands.RealReductive.RealReductiveGroup
