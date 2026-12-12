import Langlands.Representation.Shahidi.EqualRankIntertwinerCell
import Langlands.Representation.Shahidi.EqualRankExchangeMeasure
import Langlands.Representation.Shahidi.LocalCoefficientPadic
import Langlands.Representation.Shahidi.RadicalMeasures
import Langlands.Representation.Classification.ConstituentRelations

/-! # The equal-rank Mellin kernel in the lower open cell -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

local notation "r" => (n + 1)
local notation "hr" => Nat.succ_pos n
local notation "D" => twoBlocks r r hr hr
local notation "G" => GeneralLinear r F.Carrier
local notation "Mat" => Matrix (Fin r) (Fin r) F.Carrier
local notation "P[" g "]" => equalRankExchangeParabolic hr g⁻¹
set_option quotPrecheck false in
local notation "M[" g "]" => (D).leviProjection F.Carrier P[g]

private theorem equalRankLevi_first (g : G) :
    @Eq G (M[g] 0) (GeneralLinear.scalar (-1 : F.Carrierˣ) * g) := by
  have h := congrArg Prod.fst (equalRankExchangeParabolic_levi hr g⁻¹)
  simpa only [twoBlockLeviEquiv_apply, inv_inv] using h

private theorem equalRankLevi_second (g : G) : @Eq G (M[g] 1) g⁻¹ := by
  exact congrArg Prod.snd (equalRankExchangeParabolic_levi hr g⁻¹)

private theorem determinantNorm_neg_one_scalar :
    (T).determinantNorm r (GeneralLinear.scalar (-1 : F.Carrierˣ)) = 1 := by
  have hunit : (T).normalizedAbsUnits (-1) = 1 := by
    apply Units.ext
    apply NNReal.eq
    change (T).shahidiAbsoluteValue ((-1 : F.Carrierˣ) : F.Carrier) = 1
    simp
  rw [PadicField.TopologicalData.determinantNorm_scalar, hunit, one_pow]

private theorem equalRankDeterminantDensity_eq (g : G) :
    equalRankDeterminantDensity F n g = ((T).determinantNorm r g : ℝ≥0) ^ r := rfl

/-- In the inverted integration coordinate the half-modulus in the
parabolic covariance cancels the determinant density. -/
theorem equalRank_exchange_density_mul_halfModulus (g : G) :
    equalRankDeterminantDensity F n g⁻¹ * NNReal.sqrt ((T).leviModulus D M[g]) = 1 := by
  have hnorm (x : G) : ((T).determinantNorm r x : ℝ≥0) ≠ 0 :=
    Units.ne_zero ((T).determinantNorm r x)
  rw [PadicField.TopologicalData.leviModulus_twoBlocks, equalRankLevi_first, equalRankLevi_second]
  change equalRankDeterminantDensity F n g⁻¹ *
    NNReal.sqrt (↑(((T).determinantNorm r (GeneralLinear.scalar (-1 : F.Carrierˣ) * g)) ^ r /
      ((T).determinantNorm r g⁻¹) ^ r) : ℝ≥0) = 1
  simp only [map_mul, determinantNorm_neg_one_scalar, one_mul, equalRankDeterminantDensity_eq,
    map_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    inv_pow, div_inv_eq_mul, NNReal.sqrt_mul_self, inv_mul_cancel₀ (pow_ne_zero _ (hnorm g))]

private theorem equalRank_exchange_parameter (s : ℂ) (g : G) :
    (T).determinantComplexPower r (s / 2) (M[g] 0) *
      (T).determinantComplexPower r (-(s / 2)) (M[g] 1) =
        (T).determinantComplexPower r s g := by
  have hneg :
      (T).determinantComplexPower r (s / 2) (GeneralLinear.scalar (-1 : F.Carrierˣ)) = 1 := by
    apply Units.ext
    rw [PadicField.TopologicalData.determinantComplexPower_apply, determinantNorm_neg_one_scalar]
    simp
  rw [equalRankLevi_first, equalRankLevi_second]
  change (T).determinantComplexPower r (s / 2) (GeneralLinear.scalar (-1 : F.Carrierˣ) * g) *
    (T).determinantComplexPower r (-(s / 2)) g⁻¹ = _
  rw [map_mul, hneg, one_mul,
    PadicField.TopologicalData.determinantComplexPower_neg, MonoidHom.inv_apply, map_inv, inv_inv]
  have he := DFunLike.congr_fun ((T).determinantComplexPower_add r (s / 2) (s / 2)) g
  rw [show s / 2 + s / 2 = s by ring] at he
  exact he.symm

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂) (s : ℂ)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)

/-- The two matrix coefficients with opposite arguments and the full
spectral weight after inverting the equal-rank integration coordinate. -/
def equalRankExchangeMellinKernel (g : G) : ℂ :=
  ((T).determinantComplexPower r s g : ℂ) * ℓ₁ (π₁ g v₁) * ℓ₂ (π₂ g⁻¹ v₂)

set_option maxHeartbeats 2600000 in
/-- On the lower open cell the density-weighted scalar intertwining
integrand is the Mellin kernel times the translated test function. -/
theorem equalRank_exchangeScalarIntegrand_inverted
    (f : (T).ShahidiSourceSpace hr hr s π₁ π₂)
    (φ : Mat → ℂ)
    (hφ : ∀ Y, (T).shahidiSourceEval hr hr s π₁ π₂ f (lower r r F.Carrier Y) =
      φ Y • pairTensor v₁ v₂)
    (ω₁ : F.Carrierˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁) (g : G) (Y : Mat) :
    equalRankDeterminantDensity F n g⁻¹ •
      pairFunctional ℓ₁ ℓ₂ ((T).shahidiSourceEval hr hr s π₁ π₂ f
        (blockWeyl r r F.Carrier * intertwiningUnipotent r r F.Carrier (g⁻¹).val *
          lower r r F.Carrier Y)) =
      (ω₁ (-1) : ℂ) * equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * φ (Y + g.val) := by
  have he := (T).normalizedProductInduced_covariant D ((T).shahidiTwistedPair s π₁ π₂)
    f P[g] (lower r r F.Carrier (Y + g.val))
  change (T).shahidiSourceEval hr hr s π₁ π₂ f (P[g].val * lower r r F.Carrier (Y + g.val)) =
    ((NNReal.sqrt ((T).leviModulus D M[g]) : ℝ) : ℂ) •
      (D).blockTensor ((T).shahidiTwistedPair s π₁ π₂) M[g]
        ((T).shahidiSourceEval hr hr s π₁ π₂ f (lower r r F.Carrier (Y + g.val))) at he
  have hscalar : π₁ (GeneralLinear.scalar (-1 : F.Carrierˣ) * g) v₁ =
      (ω₁ (-1) : ℂ) • π₁ g v₁ := by
    rw [map_mul]
    exact hω (-1) (π₁ g v₁)
  have hg₁ := equalRankLevi_first F n g
  have hg₂ := equalRankLevi_second F n g
  have hparam := congrArg (fun z : ℂˣ => (z : ℂ)) (equalRank_exchange_parameter F n s g)
  rw [Units.val_mul, hg₁, hg₂] at hparam
  have hd : ((equalRankDeterminantDensity F n g⁻¹ : ℝ) : ℂ) *
      ((NNReal.sqrt ((T).leviModulus D M[g]) : ℝ) : ℂ) = 1 := by
    exact_mod_cast equalRank_exchange_density_mul_halfModulus F n g
  rw [intertwiningUnipotent_equalRanks, equalRankExchange_mul_lower hr, inv_inv, he, hφ]
  unfold PadicField.TopologicalData.shahidiTwistedPair
  rw [blockTensor_pairFamily_twist hr hr, LinearMap.smul_apply]
  simp only [map_smul, blockTensor_pairTensor hr hr, hg₁, hg₂, hscalar,
    pairFunctional_pairTensor, smul_eq_mul, NNReal.smul_def,
    Complex.real_smul, equalRankExchangeMellinKernel]
  rw [← mul_assoc, hd, one_mul, hparam]
  ring

end Langlands.Shahidi
