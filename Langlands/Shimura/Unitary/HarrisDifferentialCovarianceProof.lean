import Langlands.Shimura.Unitary.HarrisDifferentialCovarianceStatement
import Langlands.Shimura.Unitary.HarrisTangentCurves
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra

/-! # Covariance and uniqueness of the Harris differential -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open NormedSpace
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

@[simp] theorem factor_harrisAd (g : HarrisRealGroup n I d) (X : HarrisLieAlgebra n I) :
    (harrisAd n I d g X).factor = X.factor := by
  rw [harrisAd_apply]
  change (1 : ℂ) * X.factor * 1 = X.factor
  simp

/-- Conjugation by a real similitude preserves the real-form equation. -/
theorem harrisAd_mem_realForm (g : HarrisRealGroup n I d) {X : HarrisLieAlgebra n I}
    (hX : X ∈ harrisRealForm n I d) : harrisAd n I d g X ∈ harrisRealForm n I d := by
  let adj := harrisArchimedeanInvolution n I d
  let u := g.val.1
  refine ⟨by simpa only [factor_harrisAd] using hX.1, ?_⟩
  simp only [factor_harrisAd, matrices_harrisAd]
  change (u : I → Matrix (Fin n) (Fin n) ℂ) * X.matrices * ↑u⁻¹ +
      adj ((u : I → Matrix (Fin n) (Fin n) ℂ) * X.matrices * ↑u⁻¹) =
    algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) X.factor.re
  have h := adj.apply_conj_of_mem_similitudes g X.matrices
  change adj ((u : I → Matrix (Fin n) (Fin n) ℂ) * X.matrices * ↑u⁻¹) =
    (u : I → Matrix (Fin n) (Fin n) ℂ) * adj X.matrices * ↑u⁻¹ at h
  have hx : X.matrices + adj X.matrices =
      algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) X.factor.re := hX.2
  rw [h, ← add_mul, ← mul_add, hx, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- The exponential curve of a conjugated tangent is the conjugate curve. -/
theorem harrisExpCurve_ad (g : HarrisRealGroup n I d) {X : HarrisLieAlgebra n I}
    (hX : X ∈ harrisRealForm n I d) (t : ℝ) :
    harrisExpCurve (harrisAd n I d g X) (harrisAd_mem_realForm g hX) t =
      g * harrisExpCurve X hX t * g⁻¹ := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext j
    let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := MulEquiv.piUnits g.val.1 j
    change exp (t • (harrisAd n I d g X).matrices j) =
      (u : Matrix (Fin n) (Fin n) ℂ) * exp (t • X.matrices j) *
        (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    rw [matrices_harrisAd]
    change exp (t • ((u : Matrix (Fin n) (Fin n) ℂ) * X.matrices j *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ))) = _
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using Matrix.exp_units_conj u (t • X.matrices j)
  · change Units.mk0 (Real.exp (t * (harrisAd n I d g X).factor.re)) (Real.exp_ne_zero _) =
      g.val.2 * (Units.mk0 (Real.exp (t * X.factor.re)) (Real.exp_ne_zero _)) * g.val.2⁻¹
    rw [factor_harrisAd, mul_comm g.val.2 _, mul_inv_cancel_right]

/-- Two complex Lie actions that both give the real tangent differential agree. -/
theorem isHarrisDifferential_unique {W : Type*} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (HarrisRealGroup n I d) W}
    {σ σ' : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hσ : IsHarrisDifferential τ σ) (hσ' : IsHarrisDifferential τ σ') : σ = σ' := by
  have he : σ.toLinearMap = σ'.toLinearMap := by
    apply LinearMap.ext_on (harrisRealForm_span (n := n) (I := I) (d := d))
    intro x hx
    apply LinearMap.ext
    intro w
    change σ x w = σ' x w
    by_contra h
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr h)
    have ht := isHarrisTangent_harrisExpCurve x hx
    rw [map_sub, (hσ _ _ ht w ℓ).unique (hσ' _ _ ht w ℓ), sub_self] at hℓ
    exact hℓ rfl
  exact LieHom.ext fun x => LinearMap.congr_fun he x

/-- A differential specified by Harris tangent curves is covariant under every real
similitude. -/
theorem harrisDifferentialCovariance : HarrisDifferentialCovarianceStatement := by
  intro n I _ d W _ _ τ σ hσ g x w
  let f := (τ g).comp ((LinearMap.applyₗ (R := ℂ) w).comp σ.toLinearMap)
  let f' := (LinearMap.applyₗ (R := ℂ) (τ g w)).comp (σ.toLinearMap.comp (harrisAd n I d g))
  have he : f = f' := by
    apply LinearMap.ext_on (harrisRealForm_span (n := n) (I := I) (d := d))
    intro X hX
    change τ g (σ X w) = σ (harrisAd n I d g X) (τ g w)
    by_contra h
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr h)
    have hder := hσ _ _ (isHarrisTangent_harrisExpCurve X hX) w (ℓ.comp (τ g))
    have hder' := hσ _ _ (isHarrisTangent_harrisExpCurve _ (harrisAd_mem_realForm g hX)) (τ g w) ℓ
    have hcancel : τ g⁻¹ (τ g w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have hf : (fun t => ℓ (τ (harrisExpCurve (harrisAd n I d g X) (harrisAd_mem_realForm g hX) t)
        (τ g w))) = fun t => (ℓ.comp (τ g)) (τ (harrisExpCurve X hX t) w) := by
      funext t
      rw [harrisExpCurve_ad g hX t]
      simp only [map_mul, Module.End.mul_apply, hcancel, LinearMap.comp_apply]
    rw [hf] at hder'
    have hvalue : ℓ (τ g (σ X w)) = ℓ (σ (harrisAd n I d g X) (τ g w)) := hder.unique hder'
    exact hℓ (by rw [map_sub, hvalue, sub_self])
  exact LinearMap.congr_fun he x

end Langlands.Shimura
