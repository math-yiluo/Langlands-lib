import Langlands.Analysis.SmoothLinearDeterminant
import Langlands.Representation.Archimedean.ConjugationOrbitDirections
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # The right-invariant density in Lie group coordinates -/

noncomputable section

open Function Set Filter
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The derivative in a coordinate map, transported by right translation
to the tangent space at the identity. -/
def rightCoordinateDerivative (f : F → G) (p : F) : F →L[ℝ] E :=
  mfderiv 𝓘(ℝ, F) I (fun q ↦ f q * (f p)⁻¹) p

theorem contDiff_rightCoordinateDerivative [FiniteDimensional ℝ F]
    {f : F → G} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) :
    ContDiff ℝ ∞ (rightCoordinateDerivative I f) :=
  contDiff_clm_apply_iff.mpr (contDiff_rightLogarithmicDerivative I f hf)

omit [LieGroup I ∞ G] in
theorem rightCoordinateDerivative_eventuallyEq {f g : F → G} {p : F} (h : f =ᶠ[𝓝 p] g) :
    rightCoordinateDerivative I f p = rightCoordinateDerivative I g p := by
  have h₀ : f p = g p := h.eq_of_nhds
  have h' : (fun q ↦ f q * (f p)⁻¹) =ᶠ[𝓝 p] fun q ↦ g q * (g p)⁻¹ := by
    filter_upwards [h] with q hq
    rw [hq, h₀]
  have hh := h'.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := I)
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun A : F →L[ℝ] E ↦ A v) hh

/-- The right coordinate derivative is invertible where the coordinate map
is a smooth local diffeomorphism. -/
theorem isInvertible_rightCoordinateDerivative {f : F → G} {p : F}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ f p) :
    (rightCoordinateDerivative I f p).IsInvertible := by
  let R : Diffeomorph I I G G ∞ := {
    toEquiv := Equiv.mulRight (f p)⁻¹
    contMDiff_toFun := contMDiff_mul_right
    contMDiff_invFun := contMDiff_mul_right }
  have h := hf.comp I G (R.isLocalDiffeomorph (f p))
  exact h.isInvertible_mfderiv (by simp)

theorem rightCoordinateDerivative_comp {f : F → G} {p : F} {q : F → F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f (q p)) (hq : DifferentiableAt ℝ q p) :
    rightCoordinateDerivative I (f ∘ q) p =
      (rightCoordinateDerivative I f (q p)).comp (fderiv ℝ q p) := by
  let A (v : F) := f v * (f (q p))⁻¹
  have hR : ContMDiff I I ∞ (fun v : G ↦ v * (f (q p))⁻¹) := contMDiff_mul_right
  have hA : MDifferentiableAt 𝓘(ℝ, F) I A (q p) :=
    (hR.contMDiffAt.mdifferentiableAt (by simp)).comp (q p) hf
  have h := mfderiv_comp (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F)) (I'' := I) p hA hq.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h
  exact h

theorem rightCoordinateDerivative_conjugation {f : F → G} {p : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f p) (h : G) :
    rightCoordinateDerivative I (fun q ↦ h * f q * h⁻¹) p =
      (groupTangentConjugation I h : E →L[ℝ] E).comp
        (rightCoordinateDerivative (E := E) I f p) := by
  let A (q : F) := f q * (f p)⁻¹
  let C (g : G) := h * g * h⁻¹
  have hR : ContMDiff I I ∞ (fun v : G ↦ v * (f p)⁻¹) := contMDiff_mul_right
  have hA : MDifferentiableAt 𝓘(ℝ, F) I A p :=
    (hR.contMDiffAt.mdifferentiableAt (by simp)).comp p hf
  have hC : MDifferentiableAt I I C (A p) := mdifferentiableAt_conjugation I h (A p)
  have hh := mfderiv_comp (I := 𝓘(ℝ, F)) (I' := I) (I'' := I) p hC hA
  have hA₀ : A p = 1 := mul_inv_cancel _
  rw [hA₀] at hh
  have heq : (fun q ↦ C (f q) * (C (f p))⁻¹) = C ∘ A := by
    funext q
    simp only [C, A, comp_apply]
    group
  change (mfderiv 𝓘(ℝ, F) I (fun q ↦ C (f q) * (C (f p))⁻¹) p : F →L[ℝ] E) = _
  rw [heq]
  exact hh

variable [FiniteDimensional ℝ F]

/-- The absolute determinant of the right coordinate derivative. The equivalence
`L` specifies the normalization at the identity. -/
def rightCoordinateDensity (L : F ≃L[ℝ] E) (f : F → G) (p : F) : ℝ :=
  |((L.symm : E →L[ℝ] F).comp (rightCoordinateDerivative I f p)).det|

omit [FiniteDimensional ℝ F] in
theorem rightCoordinateDensity_pos (L : F ≃L[ℝ] E) {f : F → G} {p : F}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ f p) : 0 < rightCoordinateDensity I L f p := by
  have h := (ContinuousLinearMap.isInvertible_equiv (f := L.symm)).comp
    (isInvertible_rightCoordinateDerivative I hf)
  obtain ⟨A, hA⟩ := h
  exact abs_pos.mpr (hA ▸ IsUnit.ne_zero A.toLinearEquiv.isUnit_det')

theorem contDiffOn_rightCoordinateDensity (L : F ≃L[ℝ] E) {f : F → G}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) {U : Set F}
    (hU : IsLocalDiffeomorphOn 𝓘(ℝ, F) I ∞ f U) : ContDiffOn ℝ ∞ (rightCoordinateDensity I L f) U := by
  have hA : ContDiff ℝ ∞ (fun p ↦
      (L.symm : E →L[ℝ] F).comp (rightCoordinateDerivative I f p)) :=
    contDiff_const.clm_comp (contDiff_rightCoordinateDerivative I hf)
  refine (contDiff_continuousLinearMap_det.comp hA).contDiffOn.abs fun p hp ↦ ?_
  exact abs_pos.mp (rightCoordinateDensity_pos I L (hU ⟨p, hp⟩))

omit [FiniteDimensional ℝ F] [LieGroup I ∞ G] in
theorem rightCoordinateDensity_eventuallyEq (L : F ≃L[ℝ] E)
    {f g : F → G} {p : F} (h : f =ᶠ[𝓝 p] g) :
    rightCoordinateDensity I L f p = rightCoordinateDensity I L g p := by
  rw [rightCoordinateDensity, rightCoordinateDensity, rightCoordinateDerivative_eventuallyEq I h]

omit [FiniteDimensional ℝ F] in
theorem rightCoordinateDensity_comp (L : F ≃L[ℝ] E) {f : F → G} {p : F} {q : F → F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f (q p)) (hq : DifferentiableAt ℝ q p) :
    rightCoordinateDensity I L (f ∘ q) p =
      rightCoordinateDensity I L f (q p) * |(fderiv ℝ q p).det| := by
  rw [rightCoordinateDensity, rightCoordinateDensity, rightCoordinateDerivative_comp I hf hq,
    ← ContinuousLinearMap.comp_assoc]
  exact (congrArg abs (LinearMap.det_comp _ _)).trans (abs_mul _ _)

omit [FiniteDimensional ℝ F] in
theorem rightCoordinateDensity_conjugation (L : F ≃L[ℝ] E) {f : F → G} {p : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f p) (h : G) :
    rightCoordinateDensity I L (fun q ↦ h * f q * h⁻¹) p =
      |(groupTangentConjugation I h : E →L[ℝ] E).det| * rightCoordinateDensity I L f p := by
  let B : E →L[ℝ] E := groupTangentConjugation I h
  let A : F →L[ℝ] E := rightCoordinateDerivative I f p
  let C : F →L[ℝ] F :=
    ((L.symm : E →L[ℝ] F).comp B).comp L.toContinuousLinearMap
  have hh : (L.symm : E →L[ℝ] F).comp (B.comp A) =
      C.comp ((L.symm : E →L[ℝ] F).comp A) := by
    ext v
    change L.symm (B (A v)) = L.symm (B (L (L.symm (A v))))
    rw [L.apply_symm_apply]
  have hC : C.det = B.det := LinearMap.det_conj B.toLinearMap L.symm.toLinearEquiv
  rw [rightCoordinateDensity, rightCoordinateDensity, rightCoordinateDerivative_conjugation I hf,
    show (groupTangentConjugation I h : E →L[ℝ] E) = B from rfl, hh]
  let U := (L.symm : E →L[ℝ] F).comp A
  change |(C.comp U).det| = |B.det| * |U.det|
  calc
    |(C.comp U).det| = |C.det * U.det| := congrArg abs (LinearMap.det_comp _ _)
    _ = _ := by rw [abs_mul, hC]

omit [FiniteDimensional ℝ F] [LieGroup I ∞ G] in
theorem rightCoordinateDensity_mul_right (L : F ≃L[ℝ] E) (f : F → G) (p : F) (h : G) :
    rightCoordinateDensity I L (fun q ↦ f q * h) p = rightCoordinateDensity I L f p := by
  have heq : (fun q ↦ f q * h * (f p * h)⁻¹) = fun q ↦ f q * (f p)⁻¹ := by
    funext q
    group
  unfold rightCoordinateDensity rightCoordinateDerivative
  rw [heq]

end Langlands.Archimedean
