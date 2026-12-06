import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisRealCompactLevi
import Langlands.Shimura.PEL.HarrisRealLeviRetraction

/-! # The real Levi normalization of the Harris line stabilizer -/

noncomputable section

open NumberField Matrix
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ}

local notation "hr" => Nat.succ_pos r
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "π" => harrisRealParabolicProjection D C
local notation "l" => harrisRealLeviRetraction D C

/-- The absolute value of the line character as a real unit. -/
def harrisRealLineMagnitude : P →* ℝˣ :=
  (Units.map ((normHom : ℂ →*₀ ℝ).toMonoidHom)).comp ((MonoidHom.fst _ _).comp π)

theorem harrisRealLineMagnitude_val (p : P) :
    (harrisRealLineMagnitude D C p : ℝ) = ‖((π p).1 : ℂ)‖ := rfl

/-- The absolute similitude scale as a real unit. -/
def harrisRealScaleUnit : P →* ℝˣ where
  toFun p := scale σ (p : G)
  map_one' := Units.ext (by simp [scale])
  map_mul' p q := scale_mul σ (p : G) (q : G)

theorem harrisRealScaleUnit_val (p : P) :
    (harrisRealScaleUnit D C p : ℝ) = harrisRealLeviScale D C p := rfl

local notation "m" => harrisRealLineMagnitude D C
local notation "s" => harrisRealScaleUnit D C

private theorem scalarMatrix (v : ℝˣ) :
    (harrisMatrixAt place (chart (scalarPoint σ v)) : Mat) =
      Matrix.scalar (Fin (r + 2)) ((v : ℝ) : ℂ) := by
  change D.realMatrixEquiv C (algebraMap ℝ B (v : ℝ)) place = _
  rw [(D.realMatrixEquiv C).commutes]
  ext i j
  change (algebraMap ℝ Mat (v : ℝ)) i j = _
  simp only [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Complex.coe_algebraMap]

/-- The real scalar points, considered in the line stabilizer. -/
def harrisRealLeviScalar : ℝˣ →* P :=
  (scalarPoint σ).codRestrict P fun v =>
    mem_harrisIsotropicLineStabilizer_of_scalar hr (scalarMatrix D C v)

private theorem scalar_line (v : ℝˣ) :
    ((π (harrisRealLeviScalar D C v)).1 : ℂ) = ((v : ℝ) : ℂ) := by
  let p' : harrisIsotropicLineStabilizer (d := place) hr :=
    ⟨chart (scalarPoint σ v), (harrisRealLeviScalar D C v).property⟩
  have h := harrisIsotropicLineCharacter_smul hr p'
  change (harrisMatrixAt place (chart (scalarPoint σ v)) : Mat) *ᵥ harrisIsotropicColumn hr =
    (harrisIsotropicLineCharacter hr p' : ℂ) • harrisIsotropicColumn hr at h
  rw [scalarMatrix, Matrix.scalar_apply] at h
  change (harrisIsotropicLineCharacter hr p' : ℂ) = ((v : ℝ) : ℂ)
  simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, harrisIsotropicColumn_last, mul_one] using
    (congrFun h b).symm

private theorem scalar_magnitude (v : positiveRealScalars) : m (harrisRealLeviScalar D C v.1) = v.1 := by
  apply Units.ext
  rw [harrisRealLineMagnitude_val, scalar_line, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos v.property]

private theorem split_magnitude (t : ℝ) :
    (m (harrisRealSplitPoint D C t) : ℝ) = Real.exp t := by
  rw [harrisRealLineMagnitude_val, (harrisRealParabolicProjectionStatement D C).2 t]
  rw [Units.val_mk0, Complex.norm_exp, Complex.ofReal_re]

private theorem scale_levi (p : P) : s (l p) = s p := by
  apply Units.ext
  change Real.sqrt |((π (l p)).2.1 : ℝ)| = Real.sqrt |((π p).2.1 : ℝ)|
  rw [harrisRealParabolicProjection_levi]

private theorem lineMagnitude_levi (p : P) : m (l p) = m p := by
  apply Units.ext
  simp only [harrisRealLineMagnitude_val, harrisRealParabolicProjection_levi]

/-- The block-diagonal Levi elements with unit absolute similitude scale and
unit absolute line scalar. -/
def harrisRealNormalizedLevi : Subgroup P :=
  (l).eqLocus (MonoidHom.id P) ⊓ (s).ker ⊓ (m).ker

theorem mem_harrisRealNormalizedLevi_iff (p : P) :
    p ∈ harrisRealNormalizedLevi D C ↔ (l p = p ∧ s p = 1) ∧ m p = 1 := Iff.rfl

/-- Every real parabolic element factors into a positive central scalar, a normalized
Levi element, a relative split exponential, and an element with trivial projection. -/
def HarrisRealLeviNormalizationStatement : Prop :=
  ∀ p : P, ∃ (v : positiveRealScalars) (k : harrisRealNormalizedLevi D C) (t : ℝ) (u : P),
    π u = 1 ∧
      p = harrisRealLeviScalar D C v.1 * k.1 * harrisRealSplitPoint D C t * u

set_option maxHeartbeats 800000 in
theorem harrisRealLeviNormalizationStatement : HarrisRealLeviNormalizationStatement D C := by
  intro p
  let v : positiveRealScalars := ⟨s p, scale_mem_positiveRealScalars σ (p : G)⟩
  let t : ℝ := Real.log ((m p : ℝ) / (v.1 : ℝ))
  let z := harrisRealLeviScalar D C v.1
  let q := harrisRealSplitPoint D C t
  let y := z⁻¹ * p * q⁻¹
  let k := l y
  have hzScale : s z = s p := scale_scalarPoint σ v
  have hqScale : s q = 1 := Units.ext ((harrisRealCompactLeviStatement D C).2 t).2
  have hzLine : m z = s p := scalar_magnitude D C v
  have hqLine : m q = (s p)⁻¹ * m p := by
    apply Units.ext
    rw [split_magnitude]
    have hmp : 0 < (m p : ℝ) := by
      rw [harrisRealLineMagnitude_val]
      exact norm_pos_iff.mpr (Units.ne_zero _)
    rw [show Real.exp t = (m p : ℝ) / (v.1 : ℝ) from Real.exp_log (div_pos hmp v.property),
      Units.val_mul, Units.val_inv_eq_inv_val]
    exact div_eq_inv_mul _ _
  have hyScale : s y = 1 := by
    simp only [y, map_mul, map_inv, hzScale, hqScale, inv_one, inv_mul_cancel, mul_one]
  have hyLine : m y = 1 := by
    simp only [y, map_mul, map_inv, hzLine, hqLine, mul_inv_cancel]
  have hk : k ∈ harrisRealNormalizedLevi D C := by
    refine (mem_harrisRealNormalizedLevi_iff D C k).mpr ⟨⟨?_, ?_⟩, ?_⟩
    · exact (harrisRealLeviRetraction_eq_iff D C k y).mpr (harrisRealParabolicProjection_levi D C y)
    · exact (scale_levi D C y).trans hyScale
    · exact (lineMagnitude_levi D C y).trans hyLine
  let w := z * k * q
  have hw : π w = π p := by
    simp only [w, k, y, map_mul, map_inv, harrisRealParabolicProjection_levi]
    group
  refine ⟨v, ⟨k, hk⟩, t, w⁻¹ * p, ?_, ?_⟩
  · rw [map_mul, map_inv, hw, inv_mul_cancel]
  · change p = w * (w⁻¹ * p)
    rw [mul_inv_cancel_left]

end Langlands.Shimura.KottwitzReal
