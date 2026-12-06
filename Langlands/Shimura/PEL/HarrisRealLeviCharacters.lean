import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisRealLeviNormalization

/-! # The scalar and relative split parameters of the Harris Levi quotient -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ}

local notation "hr" => Nat.succ_pos r

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "H" => HarrisRealGroup (r + 2) (E →+* ℝ) C.distinguished
local notation "π" => harrisRealParabolicProjection D C
local notation "l" => harrisRealLeviRetraction D C

/-- The relative logarithm as a homomorphism on the line stabilizer. -/
def harrisRealRelativeParameter : P →* Multiplicative ℝ where
  toFun p := Multiplicative.ofAdd (harrisRealRankOneLogWeight D C hr (p : G))
  map_one' := congrArg Multiplicative.ofAdd (harrisRealRankOneLogWeight_one D C hr)
  map_mul' p q := congrArg Multiplicative.ofAdd
    (harrisRealRankOneLogWeight_mul_left D C hr p (q : G))

local notation "ℓ" => harrisRealRelativeParameter D C

theorem continuous_harrisRealRelativeParameter : Continuous (harrisRealRelativeParameter D C) :=
  continuous_ofAdd.comp
    ((continuous_harrisRealRankOneLogWeight D C hr).comp continuous_subtype_val)

theorem harrisRealRelativeParameter_eq_log (p : P) :
    (ℓ p).toAdd = Real.log (harrisRealLineMagnitude D C p : ℝ) -
      Real.log (harrisRealScaleUnit D C p : ℝ) := by
  let p' : harrisIsotropicLineStabilizer (d := C.distinguished) hr :=
    ⟨C.realSimilitudesEquiv D.totallyRealBasis (p : G), p.property⟩
  have hν : (p' : H).val.2 = (π p).2.1 :=
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis (p : G)
  change harrisRankOneCompactLogWeight hr (p' : H) = _
  rw [harrisRankOneCompactLogWeight_on_stabilizer, harrisIsotropicLineLogModulus]
  change Real.log ‖((π p).1 : ℂ)‖ - Real.log |((p' : H).val.2 : ℝ)| / 2 =
    Real.log ‖((π p).1 : ℂ)‖ - Real.log (Real.sqrt |((π p).2.1 : ℝ)|)
  rw [hν, Real.log_sqrt (abs_nonneg _)]

theorem harrisRealRelativeParameter_eq_of_projection {p q : P} (h : π p = π q) :
    ℓ p = ℓ q := by
  apply (Multiplicative.toAdd : Multiplicative ℝ ≃ ℝ).injective
  rw [harrisRealRelativeParameter_eq_log, harrisRealRelativeParameter_eq_log,
    harrisRealLineMagnitude_val, harrisRealLineMagnitude_val]
  change Real.log ‖((π p).1 : ℂ)‖ - Real.log (Real.sqrt |((π p).2.1 : ℝ)|) =
    Real.log ‖((π q).1 : ℂ)‖ - Real.log (Real.sqrt |((π q).2.1 : ℝ)|)
  rw [h]

theorem harrisRealRelativeParameter_scalar (v : ℝˣ) :
    ℓ (harrisRealLeviScalar D C v) = 1 := by
  let p := harrisRealLeviScalar D C v
  have ht := harrisRealRankOneTwist_eq_one_of_center D C hr 1 p
    (scalarCentral σ v).property
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) ht
  rw [harrisRealRankOneTwist_coe, one_mul, Units.val_one, ← Complex.ofReal_exp] at h
  apply (Multiplicative.toAdd : Multiplicative ℝ ≃ ℝ).injective
  apply Real.exp_injective
  rw [toAdd_one, Real.exp_zero]
  exact Complex.ofReal_injective h

theorem harrisRealRelativeParameter_split (t : ℝ) :
    ℓ (harrisRealSplitPoint D C t) = Multiplicative.ofAdd t :=
  congrArg Multiplicative.ofAdd (harrisRealSplitPoint_logWeight D C t)

theorem harrisRealScaleUnit_eq_of_projection {p q : P} (h : π p = π q) :
    harrisRealScaleUnit D C p = harrisRealScaleUnit D C q := by
  apply Units.ext
  change Real.sqrt |((π p).2.1 : ℝ)| = Real.sqrt |((π q).2.1 : ℝ)|
  rw [h]

theorem harrisRealScaleUnit_split (t : ℝ) :
    harrisRealScaleUnit D C (harrisRealSplitPoint D C t) = 1 :=
  Units.ext ((harrisRealCompactLeviStatement D C).2 t).2

theorem continuous_harrisRealScaleUnit : Continuous (harrisRealScaleUnit D C) :=
  (continuous_scale σ).comp continuous_subtype_val

theorem continuous_harrisRealLeviScalar : Continuous (harrisRealLeviScalar D C) :=
  (continuous_scalarPoint σ).subtype_mk _

private theorem continuous_splitPoint : Continuous (harrisRealSplitPoint D C) :=
  (continuous_pointsExp_smul D C (harrisRealSplitGenerator D C)).subtype_mk _

/-- The relative split group represented in the block-diagonal image of the
real line stabilizer. -/
def harrisRealLeviSplit : Multiplicative ℝ →* P where
  toFun t := l (harrisRealSplitPoint D C t.toAdd)
  map_one' := by
    have h : l (harrisRealSplitPoint D C 0) = l 1 := by
      apply (harrisRealLeviRetraction_eq_iff D C _ _).mpr
      rw [(harrisRealParabolicProjectionStatement D C).2 0, map_one]
      exact Prod.ext (Units.ext (by simp)) rfl
    simpa only [map_one, toAdd_one] using h
  map_mul' t u := by
    rw [← map_mul (l)]
    apply (harrisRealLeviRetraction_eq_iff D C _ _).mpr
    have hsplit := (harrisRealParabolicProjectionStatement D C).2
    rw [toAdd_mul, map_mul (π), hsplit, hsplit, hsplit]
    refine Prod.ext (Units.ext ?_) ?_
    · change Complex.exp (((t.toAdd + u.toAdd : ℝ)) : ℂ) =
        Complex.exp (t.toAdd : ℂ) * Complex.exp (u.toAdd : ℂ)
      rw [Complex.ofReal_add, Complex.exp_add]
    · change (1 : _) = 1 * 1
      rw [one_mul]

theorem continuous_harrisRealLeviSplit : Continuous (harrisRealLeviSplit D C) :=
  (continuous_harrisRealLeviRetraction D C).comp
    ((continuous_splitPoint D C).comp continuous_toAdd)

theorem harrisRealLeviSplit_commute (t : Multiplicative ℝ) (p : P) :
    Commute (harrisRealLeviSplit D C t) (l p) := by
  change l (harrisRealSplitPoint D C t.toAdd) * l p =
    l p * l (harrisRealSplitPoint D C t.toAdd)
  rw [← map_mul (l), ← map_mul (l)]
  apply (harrisRealLeviRetraction_eq_iff D C _ _).mpr
  rw [map_mul, map_mul, (harrisRealParabolicProjectionStatement D C).2 t.toAdd]
  refine Prod.ext (mul_comm _ _) ?_
  change (1 : _) * (π p).2 = (π p).2 * 1
  rw [one_mul, mul_one]

theorem harrisRealLeviScalar_commute (v : ℝˣ) (p : P) :
    Commute (harrisRealLeviScalar D C v) p := by
  change harrisRealLeviScalar D C v * p = p * harrisRealLeviScalar D C v
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp (scalarCentral σ v).property (p : G)).symm

/-- The block-diagonal split family commutes with the Levi image and has the usual
relative parameter. -/
def HarrisRealLeviCharactersStatement : Prop :=
  ∀ t : Multiplicative ℝ,
    ℓ (harrisRealLeviSplit D C t) = t ∧
      ∀ p : P, Commute (harrisRealLeviSplit D C t) (l p)

theorem harrisRealLeviCharactersStatement : HarrisRealLeviCharactersStatement D C := by
  intro t
  refine ⟨?_, harrisRealLeviSplit_commute D C t⟩
  calc
    _ = ℓ (harrisRealSplitPoint D C t.toAdd) :=
      harrisRealRelativeParameter_eq_of_projection D C
        (harrisRealParabolicProjection_levi D C (harrisRealSplitPoint D C t.toAdd))
    _ = t := harrisRealRelativeParameter_split D C t.toAdd

end Langlands.Shimura.KottwitzReal
