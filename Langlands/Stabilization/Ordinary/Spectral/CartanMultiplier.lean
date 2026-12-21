import Langlands.TraceFormula.Ordinary.Radius
import Langlands.Stabilization.Ordinary.Spectral.Cutoff

/-! # Real Cartan coordinates for archimedean multipliers -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Algebra Langlands.Algebra.HarishChandra
open Langlands.Stabilization.Ordinary.Spectral.Multiplier
open scoped RealInnerProductSpace ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.CartanFrame

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (C : CartanFrame L)

/-- Coordinates on the real span of the chosen frame. -/
abbrev RealSpace := EuclideanSpace ℝ (Fin C.n)

local notation "Param" => C.H →ₗ[ℂ] ℂ
local notation "W" => absoluteWeylGroup C.H

/-- Imaginary coordinates in the orthonormal frame. -/
def imaginary : (Param) →ₗ[ℝ] C.RealSpace where
  toFun Λ := WithLp.toLp 2 (fun i => (Λ (C.basis i)).im)
  map_add' Λ Γ := by ext i; simp
  map_smul' a Λ := by ext i; simp

theorem imaginary_apply (Λ : Param) (i : Fin C.n) :
    C.imaginary Λ i = (Λ (C.basis i)).im := rfl

theorem imaginary_surjective : Function.Surjective C.imaginary := by
  intro v
  refine ⟨C.basis.constr ℂ (fun i => (v i : ℂ) * Complex.I), ?_⟩
  ext i
  simp [imaginary_apply]

theorem norm_imaginary (Λ : Param) : ‖C.imaginary Λ‖ = C.parameterRadius Λ := by
  simp [EuclideanSpace.norm_eq, imaginary_apply, Real.norm_eq_abs, parameterRadius]

private theorem weyl_congr (w : W) {Λ Γ : Param} (h : C.imaginary Λ = C.imaginary Γ) :
    C.imaginary (w.val Λ) = C.imaginary (w.val Γ) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, ← norm_eq_zero, C.norm_imaginary, C.parameterRadius_weyl,
    ← C.norm_imaginary, map_sub, h, sub_self, norm_zero]

private def onImaginary (w : W) (v : C.RealSpace) :=
  C.imaginary (w.val (C.imaginary_surjective v).choose)

private theorem onImaginary_apply (w : W) (Λ : Param) :
    C.onImaginary w (C.imaginary Λ) = C.imaginary (w.val Λ) :=
  C.weyl_congr w (C.imaginary_surjective _).choose_spec

/-- Weyl action on real coordinates descended from the complex dual. -/
def weylIsometry (w : W) : C.RealSpace ≃ₗᵢ[ℝ] C.RealSpace :=
  let a : C.RealSpace →ₗᵢ[ℝ] C.RealSpace :=
    { toFun := C.onImaginary w
      map_add' := by
        intro u v
        obtain ⟨Λ, rfl⟩ := C.imaginary_surjective u
        obtain ⟨Γ, rfl⟩ := C.imaginary_surjective v
        rw [← map_add, onImaginary_apply, map_add, map_add, onImaginary_apply, onImaginary_apply]
      map_smul' := by
        intro r u
        obtain ⟨Λ, rfl⟩ := C.imaginary_surjective u
        simp only [RingHom.id_apply, ← map_smul, onImaginary_apply]
        exact congrArg C.imaginary (w.val.toLinearMap.map_smul_of_tower r Λ)
      norm_map' := by
        intro v
        obtain ⟨Λ, rfl⟩ := C.imaginary_surjective v
        change ‖C.onImaginary w (C.imaginary Λ)‖ = ‖C.imaginary Λ‖
        rw [onImaginary_apply, C.norm_imaginary, C.norm_imaginary, C.parameterRadius_weyl] }
  a.toLinearIsometryEquiv rfl

theorem weylIsometry_apply (w : W) (Λ : Param) :
    C.weylIsometry w (C.imaginary Λ) = C.imaginary (w.val Λ) := C.onImaginary_apply w Λ

theorem weylIsometry_mul (a b : W) (v : C.RealSpace) :
    C.weylIsometry (a * b) v = C.weylIsometry a (C.weylIsometry b v) := by
  obtain ⟨Λ, rfl⟩ := C.imaginary_surjective v
  simp only [weylIsometry_apply]
  rfl

/-- Restriction of the complex parameter to the real Cartan coordinates. -/
def functional (Λ : Param) : C.RealSpace →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ C.RealSpace (C.imaginary (Complex.I • Λ))) +
    (InnerProductSpace.toDual ℝ C.RealSpace (C.imaginary Λ)).smulRight Complex.I

theorem functional_apply (Λ : Param) (v : C.RealSpace) :
    C.functional Λ v = (⟪C.imaginary (Complex.I • Λ), v⟫ : ℂ) +
      (⟪C.imaginary Λ, v⟫ : ℂ) * Complex.I := by
  simp [functional, InnerProductSpace.toDual_apply_apply, Complex.real_smul]

theorem functional_weyl (w : W) (Λ : Param) (v : C.RealSpace) :
    C.functional (w.val Λ) (C.weylIsometry w v) = C.functional Λ v := by
  rw [functional_apply, functional_apply, ← map_smul, ← weylIsometry_apply,
    ← weylIsometry_apply, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

theorem im_functional (Λ : Param) :
    Complex.imCLM.comp (C.functional Λ) = InnerProductSpace.toDual ℝ C.RealSpace (C.imaginary Λ) := by
  ext v
  simp [functional_apply, InnerProductSpace.toDual_apply_apply]

theorem re_functional (Λ : Param) :
    Complex.reCLM.comp (C.functional Λ) =
      InnerProductSpace.toDual ℝ C.RealSpace (C.imaginary (Complex.I • Λ)) := by
  ext v
  simp [functional_apply, InnerProductSpace.toDual_apply_apply]

theorem norm_im_functional (Λ : Param) :
    ‖Complex.imCLM.comp (C.functional Λ)‖ = C.parameterRadius Λ := by
  rw [im_functional, LinearIsometryEquiv.norm_map, C.norm_imaginary]

theorem functional_injective : Function.Injective C.functional := by
  intro Λ Γ h
  have hi := (InnerProductSpace.toDual ℝ C.RealSpace).injective
    ((C.im_functional Λ).symm.trans (by rw [h, im_functional]))
  have hr := (InnerProductSpace.toDual ℝ C.RealSpace).injective
    ((C.re_functional Λ).symm.trans (by rw [h, re_functional]))
  apply C.basis.ext
  intro i
  apply Complex.ext
  · simpa [imaginary_apply] using congrArg (fun v : C.RealSpace => v i) hr
  · exact congrArg (fun v : C.RealSpace => v i) hi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ι : E →ₗᵢ[ℝ] C.RealSpace)

/-- Parameter on a real Cartan subspace, killing the annihilator of that subspace. -/
def restricted (Λ : Param) : E →L[ℝ] ℂ := (C.functional Λ).comp ι.toContinuousLinearMap

theorem restricted_weyl (ρ : W → E ≃ₗᵢ[ℝ] E)
    (h : ∀ w v, ι (ρ w v) = C.weylIsometry w (ι v)) (w : W) (Λ : Param) (v : E) :
    C.restricted ι (w.val Λ) (ρ w v) = C.restricted ι Λ v := by
  change C.functional (w.val Λ) (ι (ρ w v)) = C.functional Λ (ι v)
  rw [h, functional_weyl]

theorem norm_im_restricted_le (Λ : Param) :
    ‖Complex.imCLM.comp (C.restricted ι Λ)‖ ≤ C.parameterRadius Λ := by
  rw [← C.norm_im_functional]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖(Complex.imCLM.comp (C.functional Λ)) (ι v)‖ ≤ _
  exact ((Complex.imCLM.comp (C.functional Λ)).le_opNorm (ι v)).trans_eq
    (congrArg (_ * ·) (ι.norm_map v))

theorem norm_im_restricted [CompleteSpace E] {Λ : Param} (h : C.imaginary Λ ∈ Set.range ι) :
    ‖Complex.imCLM.comp (C.restricted ι Λ)‖ = C.parameterRadius Λ := by
  obtain ⟨v, hv⟩ := h
  have he : Complex.imCLM.comp (C.restricted ι Λ) = InnerProductSpace.toDual ℝ E v := by
    ext x
    change (Complex.imCLM.comp (C.functional Λ)) (ι x) = _
    rw [im_functional, ← hv, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, LinearIsometry.inner_map_map]
  rw [he, LinearIsometryEquiv.norm_map, ← norm_imaginary, ← hv, ι.norm_map]

variable [FiniteDimensional ℂ L] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "Char" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ

/-- Value of the Cartan multiplier on a character of the enveloping centre. -/
def multiplier (f : E → ℂ) (ν : Char) : ℂ :=
  laplace f (C.restricted ι (C.parameter ν))

theorem multiplier_eq (ρ : W → E ≃ₗᵢ[ℝ] E)
    (h : ∀ w v, ι (ρ w v) = C.weylIsometry w (ι v))
    {f : E → ℂ} (hf : ∀ w v, f (ρ w v) = f v)
    {ν : Char} {Λ : Param} (hΛ : IsHarishChandraParameter C.H Λ ν) :
    C.multiplier ι f ν = laplace f (C.restricted ι Λ) := by
  have : Finite W := C.split.finite_rootReflectionGroup
  obtain ⟨w, hw⟩ := ((harishChandraParameter_orbits harishChandraIsomorphism
    invariantEvaluation C.split).2 Λ (C.parameter ν)).mp ⟨ν, hΛ, C.isParameter ν⟩
  unfold multiplier
  rw [← hw, ← laplace_comp f (ρ w) (C.restricted_weyl ι ρ h w Λ),
    show f ∘ ρ w = f from funext (hf w)]

theorem multiplier_eq_of_restricted_eq (ρ : W → E ≃ₗᵢ[ℝ] E)
    (h : ∀ w v, ι (ρ w v) = C.weylIsometry w (ι v))
    {f : E → ℂ} (hf : ∀ w v, f (ρ w v) = f v)
    {ν ν' : Char} {Λ Λ' : Param} (hΛ : IsHarishChandraParameter C.H Λ ν)
    (hΛ' : IsHarishChandraParameter C.H Λ' ν')
    (he : C.restricted ι Λ = C.restricted ι Λ') :
    C.multiplier ι f ν = C.multiplier ι f ν' := by
  rw [C.multiplier_eq ι ρ h hf hΛ, C.multiplier_eq ι ρ h hf hΛ', he]

end Langlands.TraceFormula.Ordinary.CartanFrame
