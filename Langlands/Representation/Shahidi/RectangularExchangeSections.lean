import Langlands.Representation.Shahidi.RectangularExchangeCell
import Langlands.Representation.Shahidi.LocalCoefficientPadic
import Langlands.Representation.Shahidi.OpenCellValue
import Langlands.Representation.Whittaker.TwoBlockCellSectionProof
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.Derivative.MirabolicDeterminant

/-! # Evaluation of the source section in the rectangular exchange -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Whittaker
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m d : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance glMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k F.Carrier) := borel _

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "n" => (d + 1 + m)
local notation "bRank" => (d + 1 + (m + 1))
local notation "hr" => Nat.succ_pos m
local notation "hbRank" => Nat.succ_pos (d + 1 + m)
local notation "D" => twoBlocks r bRank hr hbRank
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "YMat" => Matrix (Fin (d + 1)) (Fin (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "Front" => Matrix (Fin (d + 1 + (m + 1))) (Fin (m + 1)) F.Carrier
local notation "w" => blockWeyl r bRank F.Carrier
local notation "w₀" => blockWeyl c r F.Carrier

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (d + 1 + (m + 1)) F.Carrier) V₂) (s : ℂ)
  (v₁ : V₁) (v₂ : V₂)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hbRank s π₁ π₂

/-- The actual source family contains sections of the open cell with a
prescribed pure-tensor restriction. -/
def IsRectangularExchangeSeed (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : Front → ℂ) : Prop :=
  (∀ Z, E f (w * intertwiningUnipotent r bRank F.Carrier Z) = φ Z • pairTensor v₁ v₂) ∧
    ∀ x, E f x ≠ 0 → x ∈ twoBlockCell F m n

set_option maxHeartbeats 2300000 in
/-- Extend a Schwartz–Bruhat cutoff times a pure tensor by the normalized
source covariance and by zero off the cell. -/
theorem exists_rectangularExchangeSeed (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (φ : SchwartzBruhat Front) :
    ∃ f, IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ := by
  let π₁s := twist ((T).determinantComplexPower r (s / 2)) π₁
  let π₂s := twist ((T).determinantComplexPower bRank (-(s / 2))) π₂
  have h₁ : IsSmooth π₁s :=
    (isSmooth_twist_iff _ _ ((T).isOpen_ker_determinantComplexPower r (s / 2))).mpr hπ₁
  have h₂ : IsSmooth π₂s :=
    (isSmooth_twist_iff _ _ ((T).isOpen_ker_determinantComplexPower bRank (-(s / 2)))).mpr hπ₂
  obtain ⟨f, hcell, hφ⟩ := twoBlockCellSection p F m n π₁s π₂s h₁ h₂ φ (pairTensor v₁ v₂)
  exact ⟨f, hφ, hcell.1⟩

/-- On the source radical the test section has the corner-character Fourier
integrand of its scalar cutoff. -/
theorem rectangularExchange_sourceIntegrand (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : Front → ℂ)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ) (Z : Front) :
    jacquetIntegrand m n ψ (pairFunctional ℓ₁ ℓ₂) (E f) Z =
      ψ.complex (-(Z (Fin.last n) 0)) * φ Z * (ℓ₁ v₁ * ℓ₂ v₂) := by
  change intertwiningJacquetKernel m n ψ Z *
    pairFunctional ℓ₁ ℓ₂ (E f (w * intertwiningUnipotent r bRank F.Carrier Z)) = _
  rw [intertwiningJacquetKernel_eq_neg_corner, hf.1, map_smul,
    pairFunctional_pairTensor, smul_eq_mul, mul_assoc]

/-- A singular pivot contributes zero in the exchanged scalar evaluation. -/
theorem rectangularExchange_eval_singular (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂)
    (φ : Front → ℂ) (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (Y : YMat) (H : Mat) (X : XMat) (B : Mat)
    (hH : H ∉ Set.range (Units.val : G → Mat)) :
    E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y H) *
      (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B))) = 0 := by
  by_contra hn
  obtain ⟨q, Z, he⟩ := hf.2 _ hn
  have h : lower r bRank F.Carrier (exchangeJoinRows Y H) *
      upper r bRank F.Carrier (exchangeJoinColumns X B) * w⁻¹ = q.val * lower r bRank F.Carrier Z := by
    change w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y H) * w⁻¹ *
      upper r bRank F.Carrier (exchangeJoinColumns X B) * w⁻¹ = _
    rw [mul_assoc (w * _ ) w⁻¹ _, he]
    simp [lower, mul_assoc]
    rfl
  exact hH (exists_rectangularExchange_pivot hr Y H X B q Z h)

local notation "P[" Y "," g "," X "]" => rectangularExchangeParabolic hr Y g X
set_option quotPrecheck false in
local notation "M[" Y "," g "," X "]" => (D).leviProjection F.Carrier P[Y,g,X]

private theorem exchangeLevi_first (Y : YMat) (g : G) (X : XMat) :
    @Eq G (M[Y,g,X] 0) (GeneralLinear.scalar (-1 : F.Carrierˣ) * g⁻¹) :=
  congrArg Prod.fst (rectangularExchangeParabolic_levi hr Y g X)

private theorem exchangeLevi_second (Y : YMat) (g : G) (X : XMat) :
    @Eq (GeneralLinear bRank F.Carrier) (M[Y,g,X] 1) (rectangularExchangeSecond Y g X * w₀) :=
  congrArg Prod.snd (rectangularExchangeParabolic_levi hr Y g X)

private theorem determinantNorm_neg_one_scalar :
    (T).determinantNorm r (GeneralLinear.scalar (-1 : F.Carrierˣ)) = 1 := by
  have hunit : (T).normalizedAbsUnits (-1) = 1 := by
    apply Units.ext
    apply NNReal.eq
    change (T).shahidiAbsoluteValue ((-1 : F.Carrierˣ) : F.Carrier) = 1
    simp
  rw [PadicField.TopologicalData.determinantNorm_scalar, hunit, one_pow]

/-- The determinant norm of the second Levi component is the norm of the
square pivot. -/
theorem rectangularExchangeSecond_determinantNorm (Y : YMat) (g : G) (X : XMat) :
    (T).determinantNorm bRank (rectangularExchangeSecond Y g X * w₀) = (T).determinantNorm r g := by
  have hw : (T).determinantNorm bRank w₀ = 1 :=
    NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup («T» := T) _
      ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
        ((Conductor.mem_integralSubgroup _ _ _).mp (OpenCell.blockWeyl_mem_integralSubgroup F d m)))
  have hu (Z : YMat) : determinant (upper c r F.Carrier Z) = 1 := by
    apply Units.ext
    change (upper c r F.Carrier Z).val.det = 1
    rw [← Matrix.det_transpose, ← lower_transpose, OpenCell.det_lower]
  have hl : determinant (lower c r F.Carrier X) = 1 := by
    apply Units.ext
    exact OpenCell.det_lower X
  rw [map_mul, hw, mul_one, rectangularExchangeSecond]
  change (T).normalizedAbsUnits (determinant (_ * _ * _)) = (T).normalizedAbsUnits (determinant g)
  simp only [map_mul, hu, hl, Derivative.JacquetNormalization.determinant_blockSum, map_one, one_mul, mul_one]

/-- The half-modulus in the source covariance and the spectral character of
the pivot. Both the half-modulus and the spectral character depend only on
the determinant norm of that pivot. -/
def rectangularExchangeWeight (g : G) : ℂ :=
  ((NNReal.sqrt (↑(((T).determinantNorm r g⁻¹) ^ bRank / ((T).determinantNorm r g) ^ r) : ℝ≥0) : ℝ) : ℂ) *
    ((T).determinantComplexPower r (-s) g : ℂ)

private theorem exchange_parameter (Y : YMat) (g : G) (X : XMat) :
    (T).determinantComplexPower r (s / 2) (M[Y,g,X] 0) *
      (T).determinantComplexPower bRank (-(s / 2)) (M[Y,g,X] 1) =
        (T).determinantComplexPower r (-s) g := by
  have hneg : (T).determinantComplexPower r (s / 2)
      (GeneralLinear.scalar (-1 : F.Carrierˣ)) = 1 := by
    apply Units.ext
    rw [(T).determinantComplexPower_apply, determinantNorm_neg_one_scalar F m]
    simp
  have hS : (T).determinantComplexPower bRank (-(s / 2)) (rectangularExchangeSecond Y g X * w₀) =
      (T).determinantComplexPower r (-(s / 2)) g := by
    apply Units.ext
    rw [(T).determinantComplexPower_apply, (T).determinantComplexPower_apply,
      rectangularExchangeSecond_determinantNorm F m d]
  rw [exchangeLevi_first F m d, exchangeLevi_second F m d, hS, map_mul, hneg, one_mul, map_inv,
    ← MonoidHom.inv_apply, ← (T).determinantComplexPower_neg, ← MonoidHom.mul_apply,
    ← (T).determinantComplexPower_add]
  congr 2
  ring

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3200 in
/-- The scalar intertwining integrand on the invertible pivot chart is the
product of two matrix coefficients and the transformed scalar cutoff with
the actual half-modulus and spectral weight. -/
theorem rectangularExchange_scalarIntegrand
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : Front → ℂ)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (Y : YMat) (g : G) (X : XMat) (B : Mat) :
    pairFunctional ℓ₁ ℓ₂ (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y g.val) *
      (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)))) =
      (ω₁ (-1) : ℂ) * rectangularExchangeWeight F m d s g * ℓ₁ (π₁ g⁻¹ v₁) *
        ℓ₂ (π₂ (rectangularExchangeSecond Y g X * w₀) v₂) *
        φ ((w₀⁻¹).val * rectangularExchangeLower Y g X B) := by
  let Z := (w₀⁻¹).val * rectangularExchangeLower Y g X B
  have hgeom : w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y g.val) *
      (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)) =
        P[Y,g,X].val * (w * intertwiningUnipotent r bRank F.Carrier Z) := by
    have he := congrArg (· * w) (rectangularExchange_mul_lower hr Y g X B)
    change (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y g.val) * w⁻¹ *
      upper r bRank F.Carrier (exchangeJoinColumns X B) * w⁻¹) * w =
        (P[Y,g,X].val * lower r bRank F.Carrier Z) * w at he
    rw [inv_mul_cancel_right, mul_assoc P[Y,g,X].val, lower, inv_mul_cancel_right] at he
    rwa [mul_assoc] at he
  have he := (T).normalizedProductInduced_covariant D ((T).shahidiTwistedPair s π₁ π₂)
    f P[Y,g,X] (w * intertwiningUnipotent r bRank F.Carrier Z)
  change E f (P[Y,g,X].val * (w * intertwiningUnipotent r bRank F.Carrier Z)) =
    ((NNReal.sqrt ((T).leviModulus D M[Y,g,X]) : ℝ) : ℂ) •
      (D).blockTensor ((T).shahidiTwistedPair s π₁ π₂) M[Y,g,X]
        (E f (w * intertwiningUnipotent r bRank F.Carrier Z)) at he
  have hmod : (T).leviModulus D M[Y,g,X] =
      ((T).determinantNorm r g⁻¹) ^ bRank / ((T).determinantNorm r g) ^ r := by
    rw [(T).leviModulus_twoBlocks, exchangeLevi_first F m d, exchangeLevi_second F m d, map_mul,
      determinantNorm_neg_one_scalar F m, one_mul, rectangularExchangeSecond_determinantNorm F m d]
  have hparam := congrArg (fun z : ℂˣ => (z : ℂ)) (exchange_parameter F m d s Y g X)
  rw [Units.val_mul, exchangeLevi_first F m d, exchangeLevi_second F m d] at hparam
  have hscalar : π₁ (GeneralLinear.scalar (-1 : F.Carrierˣ) * g⁻¹) v₁ =
      (ω₁ (-1) : ℂ) • π₁ g⁻¹ v₁ := by
    rw [map_mul]
    exact hω (-1) (π₁ g⁻¹ v₁)
  rw [hgeom, he, hf.1, hmod]
  unfold PadicField.TopologicalData.shahidiTwistedPair
  rw [blockTensor_pairFamily_twist hr hbRank, LinearMap.smul_apply]
  simp only [map_smul, blockTensor_pairTensor hr hbRank, exchangeLevi_first F m d,
    exchangeLevi_second F m d, hscalar, pairFunctional_pairTensor, smul_eq_mul,
    rectangularExchangeWeight, Z]
  rw [hparam]
  ring

private theorem rectangularExchange_corner (Y : YMat) (g : G) (X : XMat) (B : Mat) :
    ((w₀⁻¹).val * rectangularExchangeLower Y g X B) (Fin.last n) 0 =
      -((Y * (g⁻¹).val) (Fin.last d) 0) := by
  have hidx : blockWeylPermutation c r (Fin.last n) = (Fin.last d).castAdd r := by
    apply Fin.ext
    rw [OpenCell.blockWeylPermutation_val]
    simp
    omega
  have hw (j : Fin bRank) : w₀⁻¹ (Fin.last n) j =
      if j = (Fin.last d).castAdd r then 1 else 0 := by
    rw [blockWeyl, permutation_inv, permutation_entry]
    change (if (blockWeylPermutation c r).symm j = Fin.last n then (1 : F.Carrier) else 0) = _
    simp only [Equiv.symm_apply_eq, hidx]
  rw [Matrix.mul_apply]
  change (∑ j, (w₀⁻¹) (Fin.last n) j * rectangularExchangeLower Y g X B j 0) = _
  simp [hw, ite_mul, rectangularExchangeLower, -Fin.natAdd_eq_addNat]

set_option maxHeartbeats 4200000 in
/-- The extra upper radical in the second block contributes exactly the
source corner character on the new lower coordinate. -/
theorem rectangularExchange_scalarIntegrand_whittaker (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : glFunctionals ψ n π₂)
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : Front → ℂ)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (Y : YMat) (g : G) (X : XMat) (B : Mat) :
    let Z := (w₀⁻¹).val * rectangularExchangeLower Y g X B
    pairFunctional ℓ₁ ℓ₂.val (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y g.val) *
      (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)))) =
      (ω₁ (-1) : ℂ) * rectangularExchangeWeight F m d s g * ℓ₁ (π₁ g⁻¹ v₁) *
        ℓ₂.val (π₂ (blockSum ((1 : GeneralLinear c F.Carrier), g) * lower c r F.Carrier X * w₀) v₂) *
        (ψ.complex (-(Z (Fin.last n) 0)) * φ Z) := by
  dsimp only
  rw [rectangularExchange_scalarIntegrand F m d π₁ π₂ s v₁ v₂ ℓ₁ ℓ₂.val f φ hf ω₁ hω,
    rectangularExchange_corner F m d, neg_neg]
  let U := Y * (g⁻¹).val
  let u := upperToUnipotent c r F.Carrier (Multiplicative.ofAdd U)
  have huv : (u : GeneralLinear bRank F.Carrier) = upper c r F.Carrier U := rfl
  have hψ : (standardCharacter ψ n u : ℂ) = ψ.complex (U (Fin.last d) 0) := by
    change (upperCharacter d m ψ (Multiplicative.ofAdd U) : ℂ) = _
    rw [upperCharacter_apply, RankinSelberg.TwoBlockJacquet.sum_superdiagonal_upper]
  have hcoef : ℓ₂.val (π₂ (rectangularExchangeSecond Y g X * w₀) v₂) =
      ψ.complex (U (Fin.last d) 0) *
        ℓ₂.val (π₂ (blockSum ((1 : GeneralLinear c F.Carrier), g) * lower c r F.Carrier X * w₀) v₂) := by
    rw [rectangularExchangeSecond, mul_assoc (upper c r F.Carrier U),
      mul_assoc (upper c r F.Carrier U), ← huv, map_mul, Module.End.mul_apply, ℓ₂.property, hψ]
  rw [hcoef]
  ring

end Langlands.Shahidi
