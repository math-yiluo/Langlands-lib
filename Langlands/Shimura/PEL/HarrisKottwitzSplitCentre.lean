import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # The real split-centre decomposition for the Kottwitz section -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

theorem scale_mul (g h : σ.Points ℝ) : scale σ (g * h) = scale σ g * scale σ h := by
  apply Units.ext
  change Real.sqrt |(multiplier σ (g * h) : ℝ)| =
    Real.sqrt |(multiplier σ g : ℝ)| * Real.sqrt |(multiplier σ h : ℝ)|
  rw [map_mul, Units.val_mul, abs_mul, Real.sqrt_mul (abs_nonneg _)]

theorem scale_scalarPoint (r : positiveRealScalars) : scale σ (scalarPoint σ r.1) = r.1 := by
  apply Units.ext
  change Real.sqrt |(multiplier σ (scalarPoint σ r.1) : ℝ)| = (r.1 : ℝ)
  rw [multiplier_scalarPoint, Units.val_pow_eq_pow_val, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_of_pos r.property]

theorem scale_normOne (g : normOne σ) : scale σ g.val = 1 := by
  apply Units.ext
  change Real.sqrt |(multiplier σ g.val : ℝ)| = 1
  have hg : (multiplier σ g.val) ^ 2 = 1 := g.property
  have hg' : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) hg
  rcases sq_eq_one_iff.mp hg' with h | h <;> simp [h]

theorem normalized_scalarPoint_mul_normOne (r : positiveRealScalars) (g : normOne σ) :
    normalized σ (scalarPoint σ r.1 * g.val) = g := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ (scalarPoint σ r.1 * g.val)))⁻¹ *
    (scalarPoint σ r.1 * g.val) = g.val
  rw [scale_mul, scale_scalarPoint, scale_normOne, mul_one, inv_mul_cancel_left]

/-- Every real point has a unique factorization as a positive scalar times a
point in the norm-one section. Both factors are groups under multiplication. -/
def splitCentreEquiv : (positiveRealScalars × normOne σ) ≃* σ.Points ℝ where
  toFun p := scalarPoint σ p.1.val * p.2.val
  invFun g := (⟨scale σ g, scale_mem_positiveRealScalars σ g⟩, normalized σ g)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change scale σ (scalarPoint σ p.1.val * p.2.val) = p.1.val
      rw [scale_mul, scale_scalarPoint, scale_normOne, mul_one]
    · exact normalized_scalarPoint_mul_normOne σ p.1 p.2
  right_inv := scalarPoint_mul_normalized σ
  map_mul' p q := by
    change (scalarPoint σ (p.1.val * q.1.val)) * (p.2.val * q.2.val) =
      (scalarPoint σ p.1.val * p.2.val) * (scalarPoint σ q.1.val * q.2.val)
    rw [map_mul]
    have h := Subgroup.mem_center_iff.mp (scalarCentral σ q.1.val).property p.2.val
    change p.2.val * scalarPoint σ q.1.val = scalarPoint σ q.1.val * p.2.val at h
    calc
      _ = scalarPoint σ p.1.val * ((scalarPoint σ q.1.val * p.2.val) * q.2.val) := by
        simp only [mul_assoc]
      _ = scalarPoint σ p.1.val * ((p.2.val * scalarPoint σ q.1.val) * q.2.val) := by rw [h]
      _ = _ := by simp only [mul_assoc]

theorem continuous_scale : Continuous (scale σ) := by
  rw [Units.continuous_iff]
  have h : Continuous fun g : σ.Points ℝ => Real.sqrt |(multiplier σ g : ℝ)| :=
    Real.continuous_sqrt.comp (continuous_abs.comp
      (Units.continuous_val.comp (AlgebraInvolution.Points.continuous_multiplier σ ℝ)))
  exact ⟨h, by
    simp only [Units.val_inv_eq_inv_val]
    exact h.inv₀ fun g => (scale σ g).ne_zero⟩

theorem continuous_scalarPoint : Continuous (scalarPoint σ) := by
  let B := ℝ ⊗[ℚ] A
  let : TopologicalSpace B := moduleTopology ℝ B
  let : ContinuousAdd B := ModuleTopology.continuousAdd ℝ B
  have halg : Continuous (algebraMap ℝ B) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℝ B)
  exact ((halg.units_map (algebraMap ℝ B).toMonoidHom).prodMk
    (continuous_id.pow 2)).subtype_mk _

variable [Module.Finite ℚ A]

theorem continuous_normalized : Continuous (normalized σ) :=
  (((continuous_scalarPoint σ).comp (continuous_scale σ)).inv.mul continuous_id).subtype_mk _

/-- The two factors of `splitCentreEquiv` give the topology of the actual
real group. -/
def splitCentreContinuousEquiv : (positiveRealScalars × normOne σ) ≃ₜ* σ.Points ℝ where
  __ := splitCentreEquiv σ
  continuous_toFun := ((continuous_scalarPoint σ).comp
    (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := ((continuous_scale σ).subtype_mk _).prodMk (continuous_normalized σ)

omit [Module.Finite ℚ A] in
/-- Extend a function on the norm-one section with the prescribed
positive split-centre covariance. -/
def extendFromNormOne (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (f : normOne σ → ℂ) (g : σ.Points ℝ) : ℂ :=
  (χ (scalarCentral σ (scale σ g)) : ℂ) * f (normalized σ g)

omit [Module.Finite ℚ A] in
theorem extendFromNormOne_scalar_mul (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (f : normOne σ → ℂ) (r : positiveRealScalars) (g : σ.Points ℝ) :
    extendFromNormOne σ χ f (scalarPoint σ r.val * g) =
      (χ (scalarCentral σ r.val) : ℂ) * extendFromNormOne σ χ f g := by
  have hnorm : normalized σ (scalarPoint σ r.val * g) = normalized σ g := by
    let e := splitCentreEquiv σ
    have hr : e.symm (scalarPoint σ r.val) = (r, 1) := by
      rw [← e.symm_apply_apply (r, 1)]
      congr 1
      change scalarPoint σ r.val = scalarPoint σ r.val * 1
      rw [mul_one]
    change (e.symm (scalarPoint σ r.val * g)).2 = (e.symm g).2
    rw [map_mul, hr, Prod.snd_mul, one_mul]
  have hz : scalarCentral σ (r.val * scale σ g) =
      scalarCentral σ r.val * scalarCentral σ (scale σ g) :=
    Subtype.ext (map_mul (scalarPoint σ) _ _)
  unfold extendFromNormOne
  rw [scale_mul, scale_scalarPoint, hnorm, hz, map_mul, Units.val_mul, mul_assoc]

omit [Module.Finite ℚ A] in
theorem extendFromNormOne_apply (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (f : normOne σ → ℂ) (g : normOne σ) : extendFromNormOne σ χ f g.val = f g := by
  have h : normalized σ g.val = g := by
    apply Subtype.ext
    change (scalarPoint σ (scale σ g.val))⁻¹ * g.val = g.val
    rw [scale_normOne, map_one, inv_one, one_mul]
  rw [extendFromNormOne, scale_normOne, h]
  have hz : scalarCentral σ 1 = 1 := Subtype.ext (map_one (scalarPoint σ))
  rw [hz, map_one, Units.val_one, one_mul]

omit [Module.Finite ℚ A] in
theorem TestFunction.eq_extendFromNormOne {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) :
    f.toFun = extendFromNormOne σ χ (fun g : normOne σ => f.toFun g.val) := by
  funext g
  let r : positiveRealScalars := ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩
  exact (congrArg f.toFun (scalarPoint_mul_normalized σ g)).symm.trans
    (f.equivariant r (normalized σ g).val)

end Langlands.Shimura.KottwitzReal
