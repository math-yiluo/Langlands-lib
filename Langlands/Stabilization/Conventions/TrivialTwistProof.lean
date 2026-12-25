import Langlands.Stabilization.Conventions.TrivialTwistStatement

/-! # Proof of the trivial-twist specialization of the Levi spaces and determinants -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe u

/-- The determinant of the zero map on its own image is `1`. -/
theorem det_restrict_range_of_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V →ₗ[ℝ] V) (he : e = 0) (h : ∀ x ∈ LinearMap.range e, e x ∈ LinearMap.range e) :
    LinearMap.det (e.restrict h) = 1 := by
  subst he
  have : Subsingleton (LinearMap.range (0 : V →ₗ[ℝ] V)) := by
    rw [LinearMap.range_zero]
    infer_instance
  exact LinearMap.det_eq_one_of_subsingleton _

/-- The determinant of the zero map on the quotient by its kernel is `1`. -/
theorem quotientDet_ker_of_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V →ₗ[ℝ] V) (he : e = 0)
    (hK : LinearMap.ker e ≤ (LinearMap.ker e).comap e) :
    quotientDet (LinearMap.ker e) e hK = 1 := by
  subst he
  have : Subsingleton (V ⧸ LinearMap.ker (0 : V →ₗ[ℝ] V)) :=
    Submodule.Quotient.subsingleton_iff.mpr LinearMap.ker_zero
  exact LinearMap.det_eq_one_of_subsingleton _

/-- Restrictions of one endomorphism to equal subspaces have equal determinants. -/
theorem det_restrict_congr {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] V)
    {A B : Submodule ℝ V} (hAB : A = B) (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    LinearMap.det (f.restrict hA) = LinearMap.det (f.restrict hB) := by
  subst hAB
  rfl

namespace TwistedLeviSpaces

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (S : TwistedLeviSpaces V)

/-- At the trivial twist, `Ad(θ) − 1` is the zero endomorphism of `a_{G⁰}`. -/
theorem theta_sub_one_eq_zero (hθ : S.theta = LinearEquiv.refl ℝ S.center) :
    S.theta.toLinearMap - 1 = 0 := by
  rw [hθ, LinearEquiv.refl_toLinearMap, sub_eq_zero]
  rfl

/-- At the trivial twist, `a_G = a_{G⁰}`. -/
theorem fixedSpace_eq_center (hθ : S.theta = LinearEquiv.refl ℝ S.center) :
    S.fixedSpace = S.center := by
  rw [fixedSpace, S.theta_sub_one_eq_zero hθ, LinearMap.ker_zero, Submodule.map_top,
    Submodule.range_subtype]

/-- At the trivial twist, `a_{G⁰}^G = 0`. -/
theorem thetaRelative_eq_bot (hθ : S.theta = LinearEquiv.refl ℝ S.center) :
    S.thetaRelative = ⊥ := by
  rw [thetaRelative, S.theta_sub_one_eq_zero hθ, LinearMap.range_zero, Submodule.map_bot]

/-- At the trivial twist, `a_M^G = a_M^{G⁰}`. -/
theorem arthurRelative_eq_relative (hθ : S.theta = LinearEquiv.refl ℝ S.center) :
    S.arthurRelative = S.relative := by
  rw [arthurRelative, S.theta_sub_one_eq_zero hθ, LinearMap.range_zero]
  ext x
  rw [Submodule.mem_comap, Submodule.mem_bot]
  exact Submodule.projectionOnto_apply_eq_zero_iff _

end TwistedLeviSpaces

open TwistedLeviSpaces in
/-- The Levi spaces and determinants at the trivial twist. -/
theorem trivialTwistDeterminant : TrivialTwistDeterminantStatement.{u} := by
  intro V _ _ _ S hθ
  refine ⟨S.fixedSpace_eq_center hθ, S.thetaRelative_eq_bot hθ,
    S.arthurRelative_eq_relative hθ, fun hK => ?_, fun h₃ => ?_, fun w _ h₁ h₂ => ?_⟩
  · exact quotientDet_ker_of_eq_zero _ (S.theta_sub_one_eq_zero hθ) hK
  · exact det_restrict_range_of_eq_zero _ (S.theta_sub_one_eq_zero hθ) h₃
  · exact det_restrict_congr _ (S.arthurRelative_eq_relative hθ) h₁ h₂

end Langlands.Stabilization.Conventions
