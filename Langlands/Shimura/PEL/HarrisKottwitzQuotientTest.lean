import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientTest

/-! # The finite multiplier factor in the Harris quotient test -/

noncomputable section

open NumberField Langlands.Global Langlands.Shimura.KottwitzReal
open scoped NNReal Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Gf" => σ.FiniteAdelicPoints

/-- The finite idelic norm of the similitude multiplier. -/
def finiteMultiplierNorm : Gf →* ℝ≥0 :=
  (IdeleAbsoluteValue.finiteValue ℚ).comp (AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ))

theorem finiteMultiplierNorm_pos (g : Gf) : 0 < (finiteMultiplierNorm σ g : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((finiteMultiplierNorm σ).toHomUnits g).ne_zero)

theorem coe_finiteScale (g : Gf) :
    ((finiteScale σ g).val : ℝ) = Real.sqrt ((finiteMultiplierNorm σ g : ℝ)⁻¹) := rfl

/-- The positive real scalar separating an adelic point from the norm-one group. -/
def adelicScaleRatio : (σ.Points ℝ × Gf) →* ℝˣ where
  toFun p := scale σ p.1 * (finiteScale σ p.2).val⁻¹
  map_one' := by
    change scale σ 1 * (finiteScale σ 1).val⁻¹ = 1
    have h : scale σ 1 = 1 := by
      apply Units.ext
      change Real.sqrt |(multiplier σ 1 : ℝ)| = 1
      rw [map_one, Units.val_one, abs_one, Real.sqrt_one]
    rw [h, map_one]
    simp
  map_mul' p q := by
    change scale σ (p.1 * q.1) * (finiteScale σ (p.2 * q.2)).val⁻¹ = _
    rw [scale_mul, map_mul, Subgroup.coe_mul, mul_inv]
    ac_rfl

@[simp] theorem adelicScaleRatio_rational (γ : σ.similitudes) :
    adelicScaleRatio σ (σ.diagonalPoints ℝ γ, σ.finiteAdelicDiagonal γ) = 1 := by
  change scale σ (σ.diagonalPoints ℝ γ) * (finiteScale σ (σ.finiteAdelicDiagonal γ)).val⁻¹ = 1
  rw [finiteScale_diagonal, mul_inv_cancel]

@[simp] theorem adelicScaleRatio_scalar (r : positiveRealScalars) :
    adelicScaleRatio σ (scalarPoint σ r.val, 1) = r.val := by
  change scale σ (scalarPoint σ r.val) * (finiteScale σ 1).val⁻¹ = r.val
  rw [scale_scalarPoint, map_one]
  simp

/-- The adelic group with multiplier of idelic norm one. -/
def adelicMultiplierNormOne : Subgroup (σ.Points ℝ × Gf) := (adelicScaleRatio σ).ker

theorem mem_adelicMultiplierNormOne_iff_scale (p : σ.Points ℝ × Gf) :
    p ∈ adelicMultiplierNormOne σ ↔ scale σ p.1 = (finiteScale σ p.2).val :=
  mul_inv_eq_one

theorem mem_adelicMultiplierNormOne (p : σ.Points ℝ × Gf) :
    p ∈ adelicMultiplierNormOne σ ↔
      |(multiplier σ p.1 : ℝ)| * (finiteMultiplierNorm σ p.2 : ℝ) = 1 := by
  have h := finiteMultiplierNorm_pos σ p.2
  rw [mem_adelicMultiplierNormOne_iff_scale, ← Units.val_inj, coe_finiteScale,
    mul_eq_one_iff_eq_inv₀ h.ne']
  exact Real.sqrt_inj (abs_nonneg _) (inv_nonneg.mpr h.le)

/-- Lift the split-centre quotient to the adelic group of multiplier norm one. -/
def adelicMultiplierNormOneEquiv : (normOne σ × Gf) ≃* adelicMultiplierNormOne σ where
  toFun p := ⟨(scalarPoint σ (finiteScale σ p.2).val * p.1.val, p.2), by
    rw [mem_adelicMultiplierNormOne_iff_scale]
    change scale σ (scalarPoint σ (finiteScale σ p.2).val * p.1.val) = _
    rw [scale_mul, scale_scalarPoint, scale_normOne, mul_one]⟩
  invFun p := (normalized σ p.val.1, p.val.2)
  left_inv p := Prod.ext (normalized_scalarPoint_mul_normOne σ (finiteScale σ p.2) p.1) rfl
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change scalarPoint σ (finiteScale σ p.val.2).val * (normalized σ p.val.1).val = p.val.1
    rw [← (mem_adelicMultiplierNormOne_iff_scale σ p.val).1 p.property]
    exact scalarPoint_mul_normalized σ p.val.1
  map_mul' p q := by
    apply Subtype.ext
    change ((splitCentreEquiv σ) (finiteScale σ (p.2 * q.2), p.1 * q.1), p.2 * q.2) =
      ((splitCentreEquiv σ) (finiteScale σ p.2, p.1) *
        (splitCentreEquiv σ) (finiteScale σ q.2, q.1), p.2 * q.2)
    rw [(finiteScale σ).map_mul]
    exact Prod.ext ((splitCentreEquiv σ).map_mul (finiteScale σ p.2, p.1)
      (finiteScale σ q.2, q.1)) rfl

theorem adelicMultiplierNormOneEquiv_rational (γ : σ.similitudes) :
    (adelicMultiplierNormOneEquiv σ
      (normalized σ (σ.diagonalPoints ℝ γ), σ.finiteAdelicDiagonal γ)).val =
        (σ.diagonalPoints ℝ γ, σ.finiteAdelicDiagonal γ) := by
  refine Prod.ext ?_ rfl
  change scalarPoint σ (finiteScale σ (σ.finiteAdelicDiagonal γ)).val *
    (normalized σ (σ.diagonalPoints ℝ γ)).val = σ.diagonalPoints ℝ γ
  rw [finiteScale_diagonal]
  exact scalarPoint_mul_normalized σ _

theorem isLocallyConstant_finiteScale [Module.Finite ℚ A] :
    IsLocallyConstant (finiteScale σ) := by
  let ν := AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ)
  let U : Set Gf := ν ⁻¹' (IdeleAbsoluteValue.allIntegral ℚ : Set (FiniteIdeles ℚ))
  have hU : IsOpen U := (IdeleAbsoluteValue.allIntegral ℚ).isOpen'.preimage
    (AlgebraInvolution.Points.continuous_multiplier σ (FiniteAdeles ℚ))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen : IsOpen ((fun x : Gf => g⁻¹ * x) ⁻¹' U) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hmem : g ∈ (fun x : Gf => g⁻¹ * x) ⁻¹' U := by
    change ν (g⁻¹ * g) ∈ IdeleAbsoluteValue.allIntegral ℚ
    simp
  filter_upwards [hopen.mem_nhds hmem] with x hx
  have hnorm : finiteMultiplierNorm σ (g⁻¹ * x) = 1 :=
    IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral ℚ _ hx
  have hscale : finiteScale σ (g⁻¹ * x) = 1 := by
    apply Subtype.ext
    apply Units.ext
    rw [coe_finiteScale, hnorm, NNReal.coe_one, inv_one, Real.sqrt_one]
    rfl
  rw [map_mul, map_inv, inv_mul_eq_one] at hscale
  exact hscale.symm

theorem continuous_adelicScaleRatio [Module.Finite ℚ A] : Continuous (adelicScaleRatio σ) :=
  ((continuous_scale σ).comp continuous_fst).mul
    (continuous_subtype_val.comp ((isLocallyConstant_finiteScale σ).continuous.comp
      continuous_snd)).inv

def adelicMultiplierNormOneContinuousEquiv [Module.Finite ℚ A] :
    (normOne σ × Gf) ≃ₜ* adelicMultiplierNormOne σ where
  __ := adelicMultiplierNormOneEquiv σ
  continuous_toFun := by
    have hfinite : Continuous fun p : normOne σ × Gf => (finiteScale σ p.2).val :=
      continuous_subtype_val.comp ((isLocallyConstant_finiteScale σ).continuous.comp continuous_snd)
    exact ((((continuous_scalarPoint σ).comp hfinite).mul
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd).subtype_mk _
  continuous_invFun := ((continuous_normalized σ).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)

private def scalarCentreHom : ℝˣ →* Subgroup.center (σ.Points ℝ) where
  toFun := scalarCentral σ
  map_one' := Subtype.ext (map_one (scalarPoint σ))
  map_mul' r s := Subtype.ext (map_mul (scalarPoint σ) r s)

/-- The extension of a split-centre character that is trivial on the rational diagonal. -/
def adelicScaleCharacter (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) :
    (σ.Points ℝ × Gf) →* ℂˣ :=
  χ.comp ((scalarCentreHom σ).comp (adelicScaleRatio σ))

@[simp] theorem adelicScaleCharacter_rational (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (γ : σ.similitudes) :
    adelicScaleCharacter σ χ (σ.diagonalPoints ℝ γ, σ.finiteAdelicDiagonal γ) = 1 := by
  change (χ.comp (scalarCentreHom σ)) (adelicScaleRatio σ _) = 1
  rw [adelicScaleRatio_rational, map_one]

@[simp] theorem adelicScaleCharacter_scalar (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (r : positiveRealScalars) :
    adelicScaleCharacter σ χ (scalarPoint σ r.val, 1) = χ (scalarCentral σ r.val) := by
  change χ (scalarCentral σ (adelicScaleRatio σ _)) = _
  rw [adelicScaleRatio_scalar]

/-- Multiply by the inverse of the split-centre character on adelic points. -/
def scaleTwist (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (f : σ.Points ℝ × Gf → ℂ) (p : σ.Points ℝ × Gf) : ℂ :=
  (adelicScaleCharacter σ χ p : ℂ)⁻¹ * f p

theorem scaleTwist_mul (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    {f : σ.Points ℝ × Gf → ℂ} {d p : σ.Points ℝ × Gf}
    (h : f (d * p) = (adelicScaleCharacter σ χ d : ℂ) * f p) :
    scaleTwist σ χ f (d * p) = scaleTwist σ χ f p := by
  let a := (adelicScaleCharacter σ χ d : ℂ)
  let b := (adelicScaleCharacter σ χ p : ℂ)
  calc
    scaleTwist σ χ f (d * p) = (a * b)⁻¹ * (a * f p) := by
      simp only [scaleTwist, map_mul, Units.val_mul, h, a, b]
    _ = (a⁻¹ * a) * (b⁻¹ * f p) := by rw [mul_inv]; ring
    _ = scaleTwist σ χ f p := by
      rw [inv_mul_cancel₀ (Units.ne_zero (adelicScaleCharacter σ χ d)), one_mul]
      rfl

/-- The correction to the finite test when the real test is evaluated on
the norm-one slice. -/
def finiteWeightedTest (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (φ : Gf → ℂ) (g : Gf) :
    ℂ :=
  (χ (scalarCentral σ (finiteScale σ g).val) : ℂ) * φ g

/-- Removing the split-centre character makes the product test a function of
the normalized real point and the weighted finite test. -/
theorem scaleTwist_product_test {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : Gf → ℂ) (p : σ.Points ℝ × Gf) :
    scaleTwist σ χ (fun q => f.toFun q.1 * φ q.2) p =
      f.toFun (normalized σ p.1).val * finiteWeightedTest σ χ φ p.2 := by
  have h := f.equivariant ⟨scale σ p.1, scale_mem_positiveRealScalars σ p.1⟩ (normalized σ p.1).val
  let a := χ (scalarCentral σ (scale σ p.1))
  let b := χ (scalarCentral σ (finiteScale σ p.2).val)
  change f.toFun (scalarPoint σ (scale σ p.1) * (normalized σ p.1).val) =
    (a : ℂ) * f.toFun (normalized σ p.1).val at h
  rw [scalarPoint_mul_normalized] at h
  have hχ : adelicScaleCharacter σ χ p = a * b⁻¹ := by
    change (χ.comp (scalarCentreHom σ)) (scale σ p.1 * (finiteScale σ p.2).val⁻¹) = _
    rw [map_mul, map_inv]
    rfl
  calc
    scaleTwist σ χ (fun q => f.toFun q.1 * φ q.2) p =
        ((a : ℂ)⁻¹ * (b : ℂ)) * (((a : ℂ) * f.toFun (normalized σ p.1).val) * φ p.2) := by
      simp only [scaleTwist, hχ, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv, h]
    _ = ((a : ℂ)⁻¹ * (a : ℂ)) *
        (f.toFun (normalized σ p.1).val * ((b : ℂ) * φ p.2)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ a.ne_zero, one_mul]; rfl

theorem isLocallyConstant_finiteWeightedTest [Module.Finite ℚ A]
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) {φ : Gf → ℂ} (hφ : IsLocallyConstant φ) :
    IsLocallyConstant (finiteWeightedTest σ χ φ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(isLocallyConstant_finiteScale σ).eventually_eq g, hφ.eventually_eq g]
    with x hscale hφx
  simp only [finiteWeightedTest, hscale, hφx]

theorem hasCompactSupport_finiteWeightedTest
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) {φ : Gf → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (finiteWeightedTest σ χ φ) := by
  have hs : Function.support (finiteWeightedTest σ χ φ) = Function.support φ := by
    ext g
    simp [finiteWeightedTest, Units.ne_zero]
  simpa only [HasCompactSupport, tsupport, hs] using hφ

/-- With the inverse central character, the finite test weight cancels the real
scalar action from placing the adelic point on the norm-one slice. -/
theorem finiteWeightedTest_smul_realAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (σ.Points ℝ) V} {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter σ τ χ⁻¹) (φ : Gf → ℂ) (k : Gf) (g : normOne σ) (v : V) :
    finiteWeightedTest σ χ φ k • τ (scalarPoint σ (finiteScale σ k).val * g.val) v =
      φ k • τ g.val v := by
  let z := scalarCentral σ (finiteScale σ k).val
  rw [map_mul, Module.End.mul_apply]
  change ((χ z : ℂ) * φ k) • τ z.val (τ g.val v) = _
  rw [hχ z, smul_smul]
  change ((χ z : ℂ) * φ k * (↑((χ z)⁻¹) : ℂ)) • τ g.val v = _
  rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- On the conjugacy orbit of a rational point the geometric test is the
product of the norm-one real test and the weighted finite test. -/
theorem orbitTest_eq_mul_finiteWeightedTest {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : σ.FiniteAdelicPoints → ℂ)
    (γ : σ.similitudes) (z : QuotientPoints σ) :
    let w := z⁻¹ * rationalPoint σ γ * z
    orbitTest σ f.toFun φ γ w = f.toFun w.1.val * finiteWeightedTest σ χ φ w.2 :=
  orbitTest_eq_of_splitCentre σ χ f.toFun f.equivariant φ γ z

end Langlands.Shimura.KottwitzGlobal
