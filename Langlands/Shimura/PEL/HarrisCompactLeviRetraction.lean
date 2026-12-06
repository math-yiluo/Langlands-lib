import Langlands.Shimura.PEL.HarrisNormalizedLeviCompactness
import Langlands.Shimura.PEL.HarrisRealLeviCharacters

/-! # Retraction onto the normalized Harris Levi subgroup -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

private def mulOfCommute {M N : Type*} [Monoid M] [Monoid N] (f g : M →* N)
    (h : ∀ p q, Commute (f p) (g q)) : M →* N where
  toFun p := f p * g p
  map_one' := by simp
  map_mul' p q := by
    rw [map_mul, map_mul]
    exact (h q p).mul_mul_mul_comm _ _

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
local notation "K" => harrisRealNormalizedLevi D C
local notation "π" => harrisRealParabolicProjection D C
local notation "l" => harrisRealLeviRetraction D C
local notation "s" => harrisRealScaleUnit D C
local notation "m" => harrisRealLineMagnitude D C
local notation "ℓ" => harrisRealRelativeParameter D C
local notation "z" => harrisRealLeviScalar D C
local notation "q" => harrisRealLeviSplit D C

private def scalarInverse : P →* P :=
  (l).comp ((z).comp (invMonoidHom.comp s))

private def splitInverse : P →* P :=
  (q).comp (invMonoidHom.comp ℓ)

private def compactCore : P →* P :=
  mulOfCommute
    (mulOfCommute (scalarInverse D C) l fun p u =>
      (harrisRealLeviScalar_commute D C ((s p)⁻¹) u).map l)
    (splitInverse D C)
    (fun p u => (harrisRealLeviSplit_commute D C ((ℓ u)⁻¹) (z ((s p)⁻¹))).symm.mul_left
      (harrisRealLeviSplit_commute D C ((ℓ u)⁻¹) p).symm)

private theorem compactCore_apply (p : P) :
    compactCore D C p = l (z ((s p)⁻¹)) * l p * q ((ℓ p)⁻¹) := rfl

private theorem compactCore_formula (p : P) :
    compactCore D C p =
      l ((z (s p))⁻¹ * p * harrisRealSplitPoint D C (-(ℓ p).toAdd)) := by
  rw [compactCore_apply, map_mul (l), map_mul (l), ← map_inv (z)]
  rfl

private theorem relative_split_neg (p : P) :
    ℓ (harrisRealSplitPoint D C (-(ℓ p).toAdd)) = (ℓ p)⁻¹ :=
  (harrisRealRelativeParameter_split D C _).trans (ofAdd_neg (ℓ p).toAdd)

private theorem compactCore_mem (p : P) : compactCore D C p ∈ K := by
  let t := (ℓ p).toAdd
  let y := (z (s p))⁻¹ * p * harrisRealSplitPoint D C (-t)
  let u := l y
  have hproj : π u = π y := harrisRealParabolicProjection_levi D C y
  have hfixed : l u = u := (harrisRealLeviRetraction_eq_iff D C u y).mpr hproj
  have hz : s (z (s p)) = s p :=
    scale_scalarPoint σ ⟨s p, scale_mem_positiveRealScalars σ (p : G)⟩
  have hs : s u = 1 := by
    rw [harrisRealScaleUnit_eq_of_projection D C hproj]
    simp only [y, map_mul, map_inv, hz, inv_mul_cancel, harrisRealScaleUnit_split, one_mul]
  have ht : ℓ u = 1 := by
    rw [harrisRealRelativeParameter_eq_of_projection D C hproj]
    simp only [y, t, map_mul, map_inv, harrisRealRelativeParameter_scalar, inv_one, one_mul,
      relative_split_neg, mul_inv_cancel]
  have hm : m u = 1 := by
    apply Units.ext
    have hh := harrisRealRelativeParameter_eq_log D C u
    rw [ht, toAdd_one, hs, Units.val_one, Real.log_one, sub_zero] at hh
    have hp : 0 < (m u : ℝ) := by
      rw [harrisRealLineMagnitude_val]
      exact norm_pos_iff.mpr (Units.ne_zero _)
    exact Real.log_injOn_pos hp (by norm_num) (hh.symm.trans Real.log_one.symm)
  rw [compactCore_formula]
  exact (mem_harrisRealNormalizedLevi_iff D C u).mpr ⟨⟨hfixed, hs⟩, hm⟩

/-- The homomorphism obtained by removing the scalar and relative split factors
from the block-diagonal retraction. -/
def harrisCompactLeviRetraction : P →* K :=
  (compactCore D C).codRestrict K (compactCore_mem D C)

local notation "c" => harrisCompactLeviRetraction D C

theorem continuous_harrisCompactLeviRetraction : Continuous (harrisCompactLeviRetraction D C) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hscalar : Continuous (scalarInverse D C) :=
    (continuous_harrisRealLeviRetraction D C).comp ((continuous_harrisRealLeviScalar D C).comp
      (continuous_inv.comp (continuous_harrisRealScaleUnit D C)))
  have hsplit : Continuous (splitInverse D C) :=
    (continuous_harrisRealLeviSplit D C).comp
      (continuous_inv.comp (continuous_harrisRealRelativeParameter D C))
  exact ((hscalar.mul (continuous_harrisRealLeviRetraction D C)).mul hsplit).subtype_mk _

private theorem compactCore_eq_of_unit_parameters (p : P) (hs : s p = 1) (ht : ℓ p = 1) :
    compactCore D C p = l p := by
  simp only [compactCore_apply, hs, ht, inv_one, map_one, one_mul, mul_one]

theorem harrisCompactLeviRetraction_subtype (p : K) : c (p : P) = p := by
  apply Subtype.ext
  have h := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  have hℓ : ℓ p.val = 1 := by
    apply (Multiplicative.toAdd : Multiplicative ℝ ≃ ℝ).injective
    rw [harrisRealRelativeParameter_eq_log, h.1.2, h.2, Units.val_one, Real.log_one, sub_zero, toAdd_one]
  exact (compactCore_eq_of_unit_parameters D C p.val h.1.2 hℓ).trans h.1.1

theorem harrisCompactLeviRetraction_eq_one_of_projection (p : P) (hp : π p = 1) :
    c p = 1 := by
  have hπ : π p = π 1 := hp.trans (map_one (π)).symm
  have hs := (harrisRealScaleUnit_eq_of_projection D C hπ).trans (map_one (s))
  have hℓ := (harrisRealRelativeParameter_eq_of_projection D C hπ).trans (map_one (ℓ))
  apply Subtype.ext
  change compactCore D C p = 1
  rw [compactCore_eq_of_unit_parameters D C p hs hℓ, ← map_one (l)]
  exact (harrisRealLeviRetraction_eq_iff D C p 1).mpr hπ

theorem harrisCompactLeviRetraction_split (t : ℝ) : c (harrisRealSplitPoint D C t) = 1 := by
  apply Subtype.ext
  change compactCore D C (harrisRealSplitPoint D C t) = 1
  rw [compactCore_apply, harrisRealScaleUnit_split, harrisRealRelativeParameter_split, inv_one,
    map_one (z), map_one (l), one_mul]
  change q (Multiplicative.ofAdd t) * q ((Multiplicative.ofAdd t)⁻¹) = 1
  rw [map_inv, mul_inv_cancel]

theorem harrisCompactLeviRetraction_scalar (v : positiveRealScalars) : c (z v.1) = 1 := by
  have h : s (z v.1) = v.1 := scale_scalarPoint σ v
  apply Subtype.ext
  change compactCore D C (z v.1) = 1
  rw [compactCore_apply, h, harrisRealRelativeParameter_scalar, inv_one, map_one (q), mul_one,
    map_inv (z), map_inv (l), inv_mul_cancel]

/-- The normalized Levi retraction fixes the normalized subgroup and kills the positive
scalar group, the relative split group, and the kernel of parabolic projection. -/
def HarrisCompactLeviRetractionStatement : Prop :=
  (∀ p : K, c (p : P) = p) ∧ (∀ v : positiveRealScalars, c (z v.1) = 1) ∧
    (∀ t : ℝ, c (harrisRealSplitPoint D C t) = 1) ∧ (∀ p : P, π p = 1 → c p = 1)

theorem harrisCompactLeviRetractionStatement : HarrisCompactLeviRetractionStatement D C :=
  ⟨harrisCompactLeviRetraction_subtype D C, harrisCompactLeviRetraction_scalar D C,
    harrisCompactLeviRetraction_split D C, harrisCompactLeviRetraction_eq_one_of_projection D C⟩

end Langlands.Shimura.KottwitzReal
