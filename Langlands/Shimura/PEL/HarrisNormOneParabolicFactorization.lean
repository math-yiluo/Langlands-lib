import Langlands.Shimura.PEL.HarrisNormalizedLeviCompactness
import Langlands.Shimura.PEL.HarrisRankOneNormOneCompactPicture
import Langlands.Shimura.PEL.HarrisRealLeviCharacters

/-! # Coordinates on the signed norm-one real parabolic -/

noncomputable section

open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open NumberField

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "hr" => Nat.succ_pos r
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "P₁" => harrisNormOneIsotropicLineStabilizer D C hr
local notation "π" => harrisRealParabolicProjection D C
local notation "l" => harrisRealLeviRetraction D C
local notation "s" => harrisRealScaleUnit D C
local notation "ℓ" => harrisRealRelativeParameter D C
local notation "S" => harrisRealLeviSplit D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "M" => harrisRealNormalizedLevi D C

/-- In the full parabolic, the signed norm-one condition is the kernel of scale. -/
abbrev harrisNormOneParabolic : Subgroup P := (s).ker

local notation "P₀" => harrisNormOneParabolic D C

omit [IsScalarTower E F A] in
private theorem mem_normOne_iff_scale (g : G) : g ∈ G₁ ↔ scale σ g = 1 := by
  refine ⟨fun h => scale_normOne σ ⟨g, h⟩, fun h => ?_⟩
  change (multiplier σ g) ^ 2 = 1
  apply Units.ext
  change (multiplier σ g : ℝ) ^ 2 = 1
  have hs : Real.sqrt |(multiplier σ g : ℝ)| = 1 :=
    congrArg (fun v : ℝˣ => (v : ℝ)) h
  have ha : |(multiplier σ g : ℝ)| = 1 := by
    rw [← Real.sq_sqrt (abs_nonneg _), hs, one_pow]
  rw [← sq_abs, ha, one_pow]

/-- The two subgroup presentations of the signed norm-one parabolic agree
as topological groups. -/
def harrisNormOneParabolicEquiv : P₁ ≃ₜ* P₀ where
  toFun p := ⟨⟨p.val.val, p.property⟩, (mem_normOne_iff_scale D p.val.val).mp p.val.property⟩
  invFun p := ⟨⟨p.val.val, (mem_normOne_iff_scale D p.val.val).mpr p.property⟩, p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Inclusion of the parabolic with unit absolute scale into the signed group. -/
def harrisNormOneParabolicInclusion : P₀ →* G₁ :=
  (P₁).subtype.comp (harrisNormOneParabolicEquiv D C).symm.toMonoidHom

theorem continuous_harrisNormOneParabolicInclusion :
    Continuous (harrisNormOneParabolicInclusion D C) :=
  continuous_subtype_val.comp (harrisNormOneParabolicEquiv D C).symm.continuous

theorem harrisRealParabolicKernel_le_normOneParabolic : N ≤ P₀ := by
  intro u hu
  change π u = 1 at hu
  change s u = 1
  rw [harrisRealScaleUnit_eq_of_projection D C (hu.trans (map_one π).symm), map_one]

theorem harrisRealNormalizedLevi_le_normOneParabolic : M ≤ P₀ :=
  fun p hp => ((mem_harrisRealNormalizedLevi_iff D C p).mp hp).1.2

theorem harrisRealLeviSplit_mem_normOneParabolic (t : Multiplicative ℝ) : S t ∈ P₀ := by
  change s (l (harrisRealSplitPoint D C t.toAdd)) = 1
  rw [harrisRealScaleUnit_eq_of_projection D C (harrisRealParabolicProjection_levi D C _),
    harrisRealScaleUnit_split]

theorem harrisRealLeviRetraction_mem_normOneParabolic (p : P₀) : l p.val ∈ P₀ := by
  change s (l p.val) = 1
  rw [harrisRealScaleUnit_eq_of_projection D C (harrisRealParabolicProjection_levi D C _)]
  exact p.property

private theorem retraction_idempotent (p : P) : l (l p) = l p :=
  (harrisRealLeviRetraction_eq_iff D C _ _).mpr (harrisRealParabolicProjection_levi D C p)

private theorem relative_parameter_eq_one_of_normalized (p : M) : ℓ p.val = 1 := by
  obtain ⟨⟨_, hs⟩, hm⟩ := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  apply (Multiplicative.toAdd : Multiplicative ℝ ≃ ℝ).injective
  rw [harrisRealRelativeParameter_eq_log, hs, hm, Units.val_one, Real.log_one, sub_self,
    toAdd_one]

private theorem relative_parameter_eq_one_of_kernel (u : N) : ℓ u.val = 1 := by
  have h : π u.val = π 1 := u.property.trans (map_one π).symm
  rw [harrisRealRelativeParameter_eq_of_projection D C h, map_one]

private def normalizedLeviPart (p : P₀) : M := by
  let m := (S (ℓ p.val))⁻¹ * l p.val
  have hs : s m = 1 := (P₀).mul_mem
    ((P₀).inv_mem (harrisRealLeviSplit_mem_normOneParabolic D C _))
    (harrisRealLeviRetraction_mem_normOneParabolic D C p)
  refine ⟨m, (mem_harrisRealNormalizedLevi_iff D C m).mpr ⟨⟨?_, hs⟩, ?_⟩⟩
  · have hS : l (S (ℓ p.val)) = S (ℓ p.val) := retraction_idempotent D C _
    simp only [m, map_mul, map_inv, hS, retraction_idempotent]
  · have ht : ℓ m = 1 := by
      rw [show m = (S (ℓ p.val))⁻¹ * l p.val from rfl, map_mul, map_inv,
        (harrisRealLeviCharactersStatement D C _).1,
        harrisRealRelativeParameter_eq_of_projection D C (harrisRealParabolicProjection_levi D C _),
        inv_mul_cancel]
    have hlog := harrisRealRelativeParameter_eq_log D C m
    rw [ht, toAdd_one, hs, Units.val_one, Real.log_one, sub_zero] at hlog
    apply Units.ext
    refine Real.log_injOn_pos ?_ (Set.mem_Ioi.mpr (show (0 : ℝ) < 1 from zero_lt_one)) ?_
    · rw [Set.mem_Ioi, harrisRealLineMagnitude_val]
      exact norm_pos_iff.mpr (Units.ne_zero _)
    · simpa only [Units.val_one, Real.log_one] using hlog.symm

/-- Multiplication in split, unipotent, and compact Levi order gives
global coordinates on the signed norm-one parabolic. -/
def harrisNormOneParabolicProduct : (Multiplicative ℝ × N × M) ≃ₜ P₀ := by
  letI : Module.Finite ℚ A := D.finite_rat
  let m := normalizedLeviPart D C
  let a : P₀ → P := fun p => S (ℓ p.val)
  let unipotent : P₀ → N := fun p => ⟨(a p)⁻¹ * p.val * (m p).val⁻¹, by
    change π ((a p)⁻¹ * p.val * ((a p)⁻¹ * l p.val)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_inv,
      harrisRealParabolicProjection_levi, mul_inv_cancel]⟩
  refine
    { toFun := fun q => ⟨S q.1 * q.2.1.val * q.2.2.val, (P₀).mul_mem
        ((P₀).mul_mem (harrisRealLeviSplit_mem_normOneParabolic D C q.1)
          (harrisRealParabolicKernel_le_normOneParabolic D C q.2.1.property))
        (harrisRealNormalizedLevi_le_normOneParabolic D C q.2.2.property)⟩
      invFun := fun p => (ℓ p.val, unipotent p, m p)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro ⟨t, u, k⟩
    have ht : ℓ (S t * u.val * k.val) = t := by
      rw [map_mul, map_mul, (harrisRealLeviCharactersStatement D C t).1,
        relative_parameter_eq_one_of_kernel D C u,
        relative_parameter_eq_one_of_normalized D C k, mul_one, mul_one]
    have hu : l u.val = 1 := by
      rw [← map_one l]
      exact (harrisRealLeviRetraction_eq_iff D C _ _).mpr
        (u.property.trans (map_one π).symm)
    have hk : l k.val = k.val :=
      ((mem_harrisRealNormalizedLevi_iff D C k.val).mp k.property).1.1
    have hl : l (S t * u.val * k.val) = S t * k.val := by
      have hS : l (S t) = S t := retraction_idempotent D C _
      rw [map_mul, map_mul, hS, hu, hk, mul_one]
    apply Prod.ext ht
    apply Prod.ext <;> apply Subtype.ext
    · change (S (ℓ (S t * u.val * k.val)))⁻¹ * (S t * u.val * k.val) *
          ((S (ℓ (S t * u.val * k.val)))⁻¹ * l (S t * u.val * k.val))⁻¹ = u.val
      rw [ht, hl]
      group
    · change (S (ℓ (S t * u.val * k.val)))⁻¹ * l (S t * u.val * k.val) = k.val
      rw [ht, hl, inv_mul_cancel_left]
  · intro p
    apply Subtype.ext
    change a p * ((a p)⁻¹ * p.val * (m p).val⁻¹) * (m p).val = p.val
    group
  · exact (((continuous_harrisRealLeviSplit D C).comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) |>.mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _
  · have ht := (continuous_harrisRealRelativeParameter D C).comp
        (continuous_subtype_val : Continuous (fun p : P₀ => p.val))
    have ha : Continuous a := (continuous_harrisRealLeviSplit D C).comp ht
    have hm : Continuous fun p => (m p).val := ha.inv.mul
      ((continuous_harrisRealLeviRetraction D C).comp continuous_subtype_val)
    have hu : Continuous unipotent := ((ha.inv.mul continuous_subtype_val).mul hm.inv).subtype_mk _
    exact ht.prodMk (hu.prodMk (hm.subtype_mk _))

/-- The split group, unipotent radical, normalized Levi and norm-one compact
subgroup together cover the signed norm-one group. -/
theorem surjective_harrisNormOneParabolicProduct_mul_compact :
    Function.Surjective fun q : (Multiplicative ℝ × N × M) × harrisNormOneCompact D C =>
      harrisNormOneParabolicInclusion D C (harrisNormOneParabolicProduct D C q.1) * q.2.val := by
  intro g
  obtain ⟨⟨p, k⟩, hp⟩ := surjective_harrisNormOneIsotropicLineStabilizer_mul_compact D C hr g
  obtain ⟨q, hq⟩ := (harrisNormOneParabolicProduct D C).surjective
    (harrisNormOneParabolicEquiv D C p)
  refine ⟨(q, k), ?_⟩
  change harrisNormOneParabolicInclusion D C (harrisNormOneParabolicProduct D C q) * k.val = g
  rw [hq]
  exact hp

end Langlands.Shimura.KottwitzReal
