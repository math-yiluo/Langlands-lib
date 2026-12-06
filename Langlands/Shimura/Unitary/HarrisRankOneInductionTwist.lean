import Langlands.Shimura.Unitary.HarrisRankOneCompactPicture
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The relative character of the Harris isotropic-line stabilizer -/

noncomputable section

open Matrix
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "G" => HarrisRealGroup (r + 1) I d
local notation "σ" => harrisArchimedeanInvolution (r + 1) I d
local notation "P" => harrisIsotropicLineStabilizer (I := I) (d := d)

private def lineImage (hr : 0 < r) (g : G) : Fin (r + 1) → ℂ :=
  (harrisMatrixAt d g : A) *ᵥ harrisIsotropicColumn hr

private def lineScalar (hr : 0 < r) (g : G) : ℂ :=
  lineImage hr g (Fin.last r)

private theorem continuous_lineImage (hr : 0 < r) : Continuous (lineImage (d := d) hr) :=
  (Units.continuous_val.comp (continuous_harrisMatrixAt d)).matrix_mulVec continuous_const

private theorem continuous_lineScalar (hr : 0 < r) : Continuous (lineScalar (d := d) hr) :=
  (continuous_apply _).comp (continuous_lineImage hr)

private theorem lineImage_ne_zero (hr : 0 < r) (g : G) : lineImage hr g ≠ 0 := by
  intro h
  have hzero : harrisIsotropicColumn hr = 0 :=
    (Matrix.mulVec_injective_of_isUnit (harrisMatrixAt d g).isUnit)
      (h.trans (Matrix.mulVec_zero _).symm)
  simpa using congrFun hzero (Fin.last r)

private theorem lineImage_eq_scalar_iff (hr : 0 < r) (g : G) :
    g ∈ P hr ↔ lineImage hr g = lineScalar hr g • harrisIsotropicColumn hr := by
  rw [mem_harrisIsotropicLineStabilizer_iff]
  constructor
  · rintro ⟨a, ha⟩
    change lineImage hr g = (a : ℂ) • harrisIsotropicColumn hr at ha
    have h : lineScalar hr g = (a : ℂ) := by
      simpa [lineScalar, Pi.smul_apply, smul_eq_mul] using congrFun ha (Fin.last r)
    rw [h]
    exact ha
  · intro h
    have hne : lineScalar hr g ≠ 0 := fun hzero =>
      lineImage_ne_zero hr g (by simpa only [hzero, zero_smul] using h)
    exact ⟨Units.mk0 _ hne, h⟩

/-- In the real matrix chart, the line stabilizer is cut out by the equality of the image
column with its last coordinate times the standard column. -/
theorem isClosed_harrisIsotropicLineStabilizer (hr : 0 < r) :
    IsClosed (P hr : Set G) := by
  have heq : (P hr : Set G) =
      {g | lineImage hr g = lineScalar hr g • harrisIsotropicColumn hr} := by
    ext g
    exact lineImage_eq_scalar_iff hr g
  rw [heq]
  exact isClosed_eq (continuous_lineImage hr) ((continuous_lineScalar hr).smul continuous_const)

private theorem lineScalar_ne_zero (hr : 0 < r) (p : P hr) :
    lineScalar hr (p : G) ≠ 0 := by
  intro hzero
  have h := (lineImage_eq_scalar_iff hr (p : G)).mp p.property
  exact lineImage_ne_zero hr p (by simpa only [hzero, zero_smul] using h)

private theorem lineScalar_one (hr : 0 < r) : lineScalar hr (1 : G) = 1 := by
  simp [lineScalar, lineImage]

private theorem lineScalar_mul (hr : 0 < r) (p q : P hr) :
    lineScalar hr ((p : G) * (q : G)) = lineScalar hr (p : G) * lineScalar hr (q : G) := by
  have hq := (lineImage_eq_scalar_iff hr (q : G)).mp q.property
  have hpq : lineImage hr ((p : G) * (q : G)) =
      lineScalar hr (q : G) • lineImage hr (p : G) := by
    unfold lineImage
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    change (harrisMatrixAt d (p : G) : A) *ᵥ lineImage hr (q : G) =
      lineScalar hr (q : G) • lineImage hr (p : G)
    rw [hq, Matrix.mulVec_smul]
    rfl
  simpa only [lineScalar, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hpq (Fin.last r)

/-- The character by which the stabilizer acts on the standard isotropic line. -/
def harrisIsotropicLineCharacter (hr : 0 < r) : P hr →* ℂˣ where
  toFun p := Units.mk0 (lineScalar hr (p : G)) (lineScalar_ne_zero hr p)
  map_one' := Units.ext (lineScalar_one (d := d) hr)
  map_mul' p q := Units.ext (lineScalar_mul hr p q)

theorem harrisIsotropicLineCharacter_smul (hr : 0 < r) (p : P hr) :
    (harrisMatrixAt d (p : G) : A) *ᵥ harrisIsotropicColumn hr =
      (harrisIsotropicLineCharacter hr p : ℂ) • harrisIsotropicColumn hr := by
  change lineImage hr (p : G) = lineScalar hr (p : G) • harrisIsotropicColumn hr
  exact (lineImage_eq_scalar_iff hr (p : G)).mp p.property

theorem continuous_harrisIsotropicLineCharacter (hr : 0 < r) :
    Continuous (harrisIsotropicLineCharacter (d := d) hr) :=
  Units.isEmbedding_val₀.continuous_iff.mpr
    ((continuous_lineScalar hr).comp continuous_subtype_val)

private theorem norm_character_eq_one_of_compact (hr : 0 < r) (p : P hr)
    (hp : (p : G) ∈ harrisCompactPart) : ‖(harrisIsotropicLineCharacter hr p : ℂ)‖ = 1 := by
  have hcompact := (isCompact_harrisCompactPart (d := d)).image (continuous_lineScalar hr).norm
  have hpos : 0 < ‖(harrisIsotropicLineCharacter hr p : ℂ)‖ :=
    norm_pos_iff.mpr (Units.ne_zero (harrisIsotropicLineCharacter hr p))
  have hz (j : ℤ) : ‖(harrisIsotropicLineCharacter hr p : ℂ)‖ ^ j ∈
      (fun x : G => ‖lineScalar hr x‖) '' (harrisCompactPart (n := r + 1) (d := d) : Set G) := by
    refine ⟨(p : G) ^ j, harrisCompactPart.zpow_mem hp j, ?_⟩
    change ‖(harrisIsotropicLineCharacter hr (p ^ j) : ℂ)‖ =
      ‖(harrisIsotropicLineCharacter hr p : ℂ)‖ ^ j
    rw [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow]
  exact eq_one_of_pos_of_zpow_mem hpos hcompact
    (fun j => by simpa using hz (j : ℤ))
    (fun j => by simpa [_root_.zpow_neg, inv_pow] using hz (-(j : ℤ)))

/-- The logarithm of the modulus of the line character after dividing by
the square root of the absolute similitude multiplier. -/
def harrisIsotropicLineLogModulus (hr : 0 < r) (p : P hr) : ℝ :=
  Real.log ‖(harrisIsotropicLineCharacter hr p : ℂ)‖ -
    Real.log |((σ).multiplier (p : G) : ℝ)| / 2

@[simp] theorem harrisIsotropicLineLogModulus_one (hr : 0 < r) :
    harrisIsotropicLineLogModulus (d := d) hr 1 = 0 := by
  simp [harrisIsotropicLineLogModulus]

theorem harrisIsotropicLineLogModulus_mul (hr : 0 < r) (p q : P hr) :
    harrisIsotropicLineLogModulus hr (p * q) =
      harrisIsotropicLineLogModulus hr p + harrisIsotropicLineLogModulus hr q := by
  simp only [harrisIsotropicLineLogModulus, Subgroup.coe_mul, map_mul, Units.val_mul, norm_mul, abs_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _))
      (norm_ne_zero_iff.mpr (Units.ne_zero _)),
    Real.log_mul (abs_ne_zero.mpr (Units.ne_zero _)) (abs_ne_zero.mpr (Units.ne_zero _))]
  ring

theorem continuous_harrisIsotropicLineLogModulus (hr : 0 < r) :
    Continuous (harrisIsotropicLineLogModulus (d := d) hr) := by
  have hν : Continuous (fun p : P hr => ((σ).multiplier (p : G) : ℝ)) :=
    Units.continuous_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have ha : Continuous (fun q : P hr => ‖(harrisIsotropicLineCharacter hr q : ℂ)‖) :=
    (Units.continuous_val.comp (continuous_harrisIsotropicLineCharacter (d := d) hr)).norm
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hlogA : ContinuousAt (fun q : P hr => Real.log ‖(harrisIsotropicLineCharacter hr q : ℂ)‖)
      p :=
    ContinuousAt.comp' (f := fun q : P hr => ‖(harrisIsotropicLineCharacter hr q : ℂ)‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (Units.ne_zero
        (harrisIsotropicLineCharacter hr p)))) ha.continuousAt
  have hlogν : ContinuousAt (fun q : P hr => Real.log |((σ).multiplier (q : G) : ℝ)|) p :=
    ContinuousAt.comp' (f := fun q : P hr => |((σ).multiplier (q : G) : ℝ)|)
      (Real.continuousAt_log (abs_ne_zero.mpr (Units.ne_zero
        ((σ).multiplier (p : G))))) hν.abs.continuousAt
  exact hlogA.sub (hlogν.div_const 2)

theorem harrisIsotropicLineLogModulus_eq_zero_of_compact (hr : 0 < r) (p : P hr)
    (hp : (p : G) ∈ harrisCompactPart) : harrisIsotropicLineLogModulus hr p = 0 := by
  have hν := ((mem_harrisCompactPart_iff (p : G)).mp hp).2
  simp [harrisIsotropicLineLogModulus, norm_character_eq_one_of_compact hr p hp, hν]

/-- The holomorphic family of relative characters of the isotropic-line stabilizer. -/
def harrisRankOneInductionTwist (hr : 0 < r) (s : ℂ) : P hr →* ℂˣ where
  toFun p := Units.mk0 (Complex.exp (s * (harrisIsotropicLineLogModulus hr p : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp [harrisIsotropicLineLogModulus_one])
  map_mul' p q := Units.ext (by
    change Complex.exp (s * (harrisIsotropicLineLogModulus hr (p * q) : ℂ)) = _
    rw [harrisIsotropicLineLogModulus_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
    rfl)

@[simp] theorem harrisRankOneInductionTwist_coe (hr : 0 < r) (s : ℂ) (p : P hr) :
    (harrisRankOneInductionTwist hr s p : ℂ) =
      Complex.exp (s * (harrisIsotropicLineLogModulus hr p : ℂ)) := rfl

theorem continuous_harrisRankOneInductionTwist (hr : 0 < r) (s : ℂ) :
    Continuous (harrisRankOneInductionTwist (d := d) hr s) := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_harrisIsotropicLineLogModulus hr)))

theorem differentiable_harrisRankOneInductionTwist (hr : 0 < r) (p : P hr) :
    Differentiable ℂ fun s : ℂ => (harrisRankOneInductionTwist hr s p : ℂ) :=
  Complex.differentiable_exp.comp (differentiable_id.mul_const _)

theorem harrisRankOneInductionTwist_eq_one_of_compact (hr : 0 < r) (s : ℂ) (p : P hr)
    (hp : (p : G) ∈ harrisCompactPart) : harrisRankOneInductionTwist hr s p = 1 :=
  Units.ext (by simp [harrisIsotropicLineLogModulus_eq_zero_of_compact hr p hp])

theorem norm_harrisRankOneInductionTwist_imaginary (hr : 0 < r) (t : ℝ) (p : P hr) :
    ‖(harrisRankOneInductionTwist hr (Complex.I * (t : ℂ)) p : ℂ)‖ = 1 := by
  rw [harrisRankOneInductionTwist_coe, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

/-- The isotropic-line stabilizer is closed and its relative twists form an entire
family of continuous characters, trivial on the compact intersection and unitary at
imaginary parameters. -/
def HarrisRankOneInductionTwistStatement (hr : 0 < r) : Prop :=
  IsClosed (P hr : Set G) ∧
    (∀ s : ℂ, Continuous (harrisRankOneInductionTwist (d := d) hr s)) ∧
    (∀ p : P hr, Differentiable ℂ fun s : ℂ => (harrisRankOneInductionTwist hr s p : ℂ)) ∧
    (∀ (s : ℂ) (p : P hr), (p : G) ∈ harrisCompactPart → harrisRankOneInductionTwist hr s p = 1) ∧
    (∀ (t : ℝ) (p : P hr), ‖(harrisRankOneInductionTwist hr (Complex.I * (t : ℂ)) p : ℂ)‖ = 1)

theorem harrisRankOneInductionTwistProperties (hr : 0 < r) :
    HarrisRankOneInductionTwistStatement (d := d) hr :=
  ⟨isClosed_harrisIsotropicLineStabilizer hr, continuous_harrisRankOneInductionTwist hr,
    differentiable_harrisRankOneInductionTwist hr, harrisRankOneInductionTwist_eq_one_of_compact hr,
    norm_harrisRankOneInductionTwist_imaginary hr⟩

end Langlands.Shimura
