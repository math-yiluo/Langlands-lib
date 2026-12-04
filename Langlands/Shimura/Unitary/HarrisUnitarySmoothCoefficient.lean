import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Smoothness of finite-dimensional norm-one coefficients -/

noncomputable section

open NormedSpace
open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d
local notation "hG" => isExpLieAlgebra_of_isClosed G (isClosed_harrisUnitaryGroup n I d)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (HarrisUnitaryGroup n I d) W} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- Along the one-parameter subgroup of a real model element, the matrix of a representation
with the supplied differential is the exponential of the matrix of that differential. -/
theorem harrisUnitaryCoefficient_toMatrix_exp {m : ℕ} (b : Module.Basis (Fin m) ℂ W)
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (Y : S) (t : ℝ) :
    LinearMap.toMatrixAlgEquiv b (ρ (E (t • Y))) =
      exp (t • LinearMap.toMatrixAlgEquiv b (ξ (HarrisUnitaryLieAlgebra.mk (Y : M)))) := by
  let A := LinearMap.toMatrixAlgEquiv b
  let X := HarrisUnitaryLieAlgebra.mk (Y : M)
  let C := A (ξ X)
  let Φ (s : ℝ) := A (ρ (E (s • Y)))
  have hΦ (s : ℝ) : HasDerivAt Φ (Φ s * C) s := by
    let e : (Fin m → Fin m → ℂ) →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have he : HasDerivAt (fun u => Matrix.of.symm (Φ u)) (Matrix.of.symm (Φ s * C)) s := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      let ℓ := (b.coord i).comp (ρ (E (s • Y)))
      have h := hξ (fun v => E (v • Y)) X (isHarrisUnitaryTangent_exp Y) (b j) ℓ
      have hd : HasDerivAt (fun u => ℓ (ρ (E ((u - s) • Y)) (b j))) (ℓ (ξ X (b j))) s :=
        HasDerivAt.comp_sub_const (f := fun v => ℓ (ρ (E (v • Y)) (b j))) s s
          (by rw [sub_self]; exact h)
      have hp (u : ℝ) : E (s • Y) * E ((u - s) • Y) = E (u • Y) := by
        calc E (s • Y) * E ((u - s) • Y) = E ((s + (u - s)) • Y) :=
              ((hG).expG_add_smul Y s (u - s)).symm
          _ = E (u • Y) := by rw [show s + (u - s) = u by ring]
      have hf : (fun u => ℓ (ρ (E ((u - s) • Y)) (b j))) =
          fun u => Matrix.of.symm (Φ u) i j := by
        funext u
        simp only [ℓ, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, hp, Φ, A,
          Matrix.of_symm_apply, LinearMap.toMatrixAlgEquiv_apply, Module.Basis.coord_apply]
      have hv : ℓ (ξ X (b j)) = Matrix.of.symm (Φ s * C) i j := by
        simp only [ℓ, LinearMap.comp_apply, Φ, C, A, ← map_mul, Module.End.mul_apply,
          Matrix.of_symm_apply, LinearMap.toMatrixAlgEquiv_apply, Module.Basis.coord_apply]
      rw [hf, hv] at hd
      exact hd
    exact e.hasFDerivAt.comp_hasDerivAt s he
  let Ψ (s : ℝ) := Φ s * exp (s • (-C))
  have hΨ (s : ℝ) : HasDerivAt Ψ (0 : Matrix (Fin m) (Fin m) ℂ) s := by
    have h := (hΦ s).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-C) s)
    rw [neg_mul, mul_neg, ← mul_assoc, add_neg_cancel] at h
    exact h
  have hc : Ψ t = Ψ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hΨ s).differentiableAt) (fun s => (hΨ s).deriv) t 0
  have hΦ₀ : Φ 0 = 1 := by
    change A (ρ ((hG).expG ((0 : ℝ) • Y))) = 1
    rw [zero_smul, (hG).expG_zero, map_one, map_one]
  have hunit : exp (t • (-C)) * exp (t • C) = 1 := by
    have h := exp_add_of_commute' (((Commute.refl C).neg_left.smul_left t).smul_right t)
    rw [← smul_add, neg_add_cancel, smul_zero, exp_zero] at h
    exact h.symm
  change Φ t = exp (t • C)
  have h := congrArg (fun Z => Z * exp (t • C)) hc
  simpa only [Ψ, mul_assoc, hunit, mul_one, hΦ₀, zero_smul, exp_zero, one_mul] using h

/-- The matrix of a differentiable finite-dimensional representation is smooth in each
right-translated exponential chart. -/
theorem contDiff_harrisUnitaryCoefficient_toMatrix {m : ℕ} (b : Module.Basis (Fin m) ℂ W)
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (g : G) :
    ContDiff ℝ ∞ (fun Y : S => LinearMap.toMatrixAlgEquiv b (ρ (E Y * g))) := by
  let T : S →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    ((LinearMap.toMatrixAlgEquiv b).toLinearMap.comp ξ.toLinearMap).restrictScalars ℝ ∘ₗ
      (show S →ₗ[ℝ] HarrisUnitaryLieAlgebra n I from (S : Submodule ℝ M).subtype)
  have he (Y : S) : LinearMap.toMatrixAlgEquiv b (ρ (E Y * g)) =
      exp (T Y) * LinearMap.toMatrixAlgEquiv b (ρ g) := by
    rw [map_mul, map_mul]
    congr 1
    have h := harrisUnitaryCoefficient_toMatrix_exp b hξ Y 1
    simp only [one_smul] at h
    exact h
  simp only [he]
  exact ((contDiff_exp _).comp T.toContinuousLinearMap.contDiff).mul contDiff_const

variable [Module.Finite ℂ W]

/-- Taking a matrix coefficient, including after inversion, preserves exponential-chart
smoothness of the representation. -/
theorem contDiff_harrisUnitaryCoefficient {ℓ : W →ₗ[ℂ] ℂ}
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (w : W) (g : G) :
    ContDiff ℝ ∞ (fun Y : S => ℓ (ρ (E Y * g) w)) := by
  let b := Module.finBasis ℂ W
  let L : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ →ₗ[ℂ] ℂ :=
    ℓ.comp (((LinearMap.applyₗ (R := ℂ) w : (W →ₗ[ℂ] W) →ₗ[ℂ] W)).comp
      (LinearMap.toMatrixAlgEquiv b).symm.toLinearMap)
  have h := (L.restrictScalars ℝ).toContinuousLinearMap.contDiff.comp
    (contDiff_harrisUnitaryCoefficient_toMatrix b hξ g)
  have he : (fun Y : S => ℓ (ρ (E Y * g) w)) = ⇑(L.restrictScalars ℝ).toContinuousLinearMap ∘
      fun Y => LinearMap.toMatrixAlgEquiv b (ρ (E Y * g)) := by
    funext Y
    simp [L]
  rw [he]
  exact h

/-- Matrix coefficients of the inverse group element are smooth in the same charts. -/
theorem contDiff_harrisUnitaryCoefficient_inv {ℓ : W →ₗ[ℂ] ℂ}
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (w : W) (g : G) :
    ContDiff ℝ ∞ (fun Y : S => ℓ (ρ (E Y * g)⁻¹ w)) := by
  have hg (Y : S) : (E Y * g)⁻¹ = g⁻¹ * E (-Y) := by
    change ((hG).expG Y * g)⁻¹ = g⁻¹ * (hG).expG (-Y)
    rw [mul_inv_rev, (hG).expG_neg]
  simp only [hg, map_mul, Module.End.mul_apply]
  have h := (contDiff_harrisUnitaryCoefficient (ℓ := ℓ.comp (ρ g⁻¹)) hξ w 1).comp
    (contDiff_id.neg)
  simpa only [Function.comp_def, id_eq, mul_one, LinearMap.comp_apply] using h

end Langlands.Shimura
