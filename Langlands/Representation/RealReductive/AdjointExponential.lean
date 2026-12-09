import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The adjoint action of an exponential -/

noncomputable section

set_option autoImplicit false

open NormedSpace

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie adjoint endomorphism as a continuous linear map. -/
def continuousAd (X : R.lieAlgebra) : R.lieAlgebra →L[ℝ] R.lieAlgebra :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ R.lieAlgebra X)

@[simp] theorem continuousAd_apply (X Y : R.lieAlgebra) : R.continuousAd X Y = ⁅X, Y⁆ := rfl

/-- The velocity of adjoint conjugation along the one-parameter subgroup of `X`. -/
theorem hasDerivAt_adjoint_exp_smul_apply (X Y : R.lieAlgebra) (t : ℝ) :
    HasDerivAt (fun s : ℝ => R.adjoint (R.exp (s • X)) Y)
      (⁅X, R.adjoint (R.exp (t • X)) Y⁆) t := by
  let f (s : ℝ) := NormedSpace.exp (s • (X : A)) * (Y : A) * NormedSpace.exp (s • -(X : A))
  have hf (s : ℝ) : (R.adjoint (R.exp (s • X)) Y : A) = f s := by
    rw [R.coe_adjoint_apply, ← map_inv, ← R.exp_neg, ← smul_neg, R.coe_toUnits_exp, R.coe_toUnits_exp]
    rfl
  have hd : HasDerivAt f ((X : A) * f t - f t * (X : A)) t := by
    have h₁ := (hasDerivAt_exp_smul_const' (X : A) t).mul_const (Y : A)
    have h₂ := hasDerivAt_exp_smul_const (-(X : A)) t
    simpa only [f, ← mul_assoc, mul_neg, sub_eq_add_neg] using h₁.fun_mul h₂
  obtain ⟨q, hq⟩ := R.lieAlgebra.toSubmodule.exists_isCompl
  let p := (R.lieAlgebra.toSubmodule.projectionOnto q hq).toContinuousLinearMap
  have hp (Z : R.lieAlgebra) : p (Z : A) = Z := Submodule.projectionOnto_apply_left hq Z
  have hp' : p ((X : A) * f t - f t * (X : A)) = ⁅X, R.adjoint (R.exp (t • X)) Y⁆ := by
    rw [← hf t]
    exact hp ⁅X, R.adjoint (R.exp (t • X)) Y⁆
  have h := p.hasFDerivAt.comp_hasDerivAt t hd
  rw [hp'] at h
  simpa only [Function.comp_def, ← hf, hp] using h

private local instance : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing

/-- The group adjoint of `exp X` is the exponential of the Lie adjoint of `X`. -/
theorem adjoint_exp_apply (X Y : R.lieAlgebra) :
    R.adjoint (R.exp X) Y = NormedSpace.exp (R.continuousAd X) Y := by
  let D := R.continuousAd X
  let f (t : ℝ) := R.adjoint (R.exp (t • X)) Y
  let v (t : ℝ) := NormedSpace.exp (t • -D) (f t)
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have h₁ := hasDerivAt_exp_smul_const (-D) t
    have h₂ : HasDerivAt f (D (f t)) t := R.hasDerivAt_adjoint_exp_smul_apply X Y t
    simpa only [v, mul_apply_eq_comp, neg_apply, map_neg,
      neg_add_cancel, add_neg_cancel] using h₁.clm_apply h₂
  have hv₀ : v 0 = Y := by simp [v, f]
  have he := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv) 1 0
  have he' : NormedSpace.exp (-D) (R.adjoint (R.exp X) Y) = Y := by
    simpa only [hv₀, v, f, one_smul] using he
  have hD : NormedSpace.exp D * NormedSpace.exp (-D) = 1 := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (R.lieAlgebra →L[ℝ] R.lieAlgebra)
    rw [← NormedSpace.exp_add_of_commute
      (𝔸 := R.lieAlgebra →L[ℝ] R.lieAlgebra) (Commute.refl D).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have h := congrArg (NormedSpace.exp D : R.lieAlgebra →L[ℝ] R.lieAlgebra) he'
  rwa [← mul_apply_eq_comp, hD, one_apply_eq_self] at h

end Langlands.RealReductive.RealReductiveGroup
