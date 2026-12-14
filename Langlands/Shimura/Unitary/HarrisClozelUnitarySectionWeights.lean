import Langlands.Shimura.Unitary.HarrisClozelUnitarySatakeScalar
import Langlands.Shimura.Unitary.KottwitzSplitChartSatakeWeights
import Langlands.Representation.Conductor.OrderedUnramifiedProductComparison

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality (FinitePlacesAbove)
open Langlands.Conductor.OrderedUnramifiedProductComparison Langlands.Unramified
open Langlands.BaseChange (regularElementaryRho)
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Shimura.UnitaryFundamentalLemma
open KottwitzUnramified KottwitzLocal SatakeAlgebra LevelHecke CentralSimpleUnitaryData

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {r p : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "I" => Fin (r + 1)
local notation "Λ₀" => unitaryCocharacters E K P (r + 1)

/-- A single matrix exponent at a CM place. -/
def positionExponent (w : W) (k : I) : Exponents K (r + 1) p := fun u i =>
  if u = w ∧ i = k then 1 else 0

omit [IsTotallyComplex K] in
theorem sum_positionExponent (b : Exponents K (r + 1) p) :
    ∑ w : W, ∑ k : I, b w k • positionExponent w k = b := by
  funext u i
  simp [Finset.sum_apply, positionExponent, ite_and]

variable (E) in
omit [NumberField E] in
/-- Norm on a coordinate generator gives the cocharacter defining the base-change root. -/
theorem normExponentHom_position (w : W) (k : I) :
    normExponentHom E (positionExponent w k) =
      (⟨positionCocharacter E P (r + 1) w k, positionCocharacter_snd (E := E) w k⟩ : Λ₀) := by
  apply unitaryExponentHom_injective
  funext u i
  have hw : placeConj (E := E) P u = w ↔ u = placeConj (E := E) P w := by
    constructor
    · intro h; rw [← h, placeConj_placeConj]
    · intro h; rw [h, placeConj_placeConj]
  have hi : Fin.rev i = k ↔ i = Fin.rev k := by
    constructor
    · intro h; rw [← h, Fin.rev_rev]
    · intro h; rw [h, Fin.rev_rev]
  rw [unitaryExponentHom_normExponentHom]
  change normExponents E (positionExponent w k) u i = (positionCocharacter E P (r + 1) w k).1.1 u i
  simp only [normExponents, positionExponent, hw, hi]
  rfl

variable {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (ξ : unitaryTorus c →* ℂˣ)

theorem unitaryNormCharacter_position (w : W) (k : I) :
    unitaryNormCharacter c ξ (Multiplicative.ofAdd (positionExponent w k)) =
      ξ (unitaryPositionPoint c w k) := by
  change ξ (unitaryCocharHom c (Multiplicative.ofAdd (normExponentHom E (positionExponent w k)))) = _
  rw [normExponentHom_position]
  rfl

theorem unitaryNormCharacter_prod (b : Exponents K (r + 1) p) :
    unitaryNormCharacter c ξ (Multiplicative.ofAdd b) =
      ∏ w : W, ∏ k : I, ξ (unitaryPositionPoint c w k) ^ b w k := by
  conv_lhs => rw [← sum_positionExponent b]
  simp only [ofAdd_sum, ofAdd_zsmul, map_prod, map_zpow, unitaryNormCharacter_position]

private theorem regularRho_eq (b : I → ℤ) :
    regularElementaryRho b = ∑ k : I, ((r : ℤ) - 2 * (k : ℤ)) * b k := by
  apply neg_injective
  rw [← pairSum_eq]
  simp only [regularElementaryRho, ← Finset.sum_neg_distrib, neg_sub]

/-- The half-modulus in the section cancels the normalizing factor on the unitary
position values at one place. -/
theorem unitaryPosition_sectionWeight (w : W) (b : I → ℤ) :
    sphericalSectionWeight (p ^ inertiaDegree w) (unitaryPositionValue c (complexSqrtPrime P) ξ w) b =
      ((∏ k : I, ξ (unitaryPositionPoint c w k) ^ b k : ℂˣ) : ℂ) := by
  let s := (complexSqrtPrime P).1
  have hs : (s : ℂ) = (Real.sqrt (p : ℝ) : ℂ) := by
    change (Real.sqrt (residuePrime P : ℝ) : ℂ) = _
    rw [KottwitzDual.residuePrime_rationalPrimePlace']
  have he : ∏ k : I, unitaryPositionValue c (complexSqrtPrime P) ξ w k ^ b k =
      (∏ k : I, ξ (unitaryPositionPoint c w k) ^ b k) *
        s ^ ((inertiaDegree w : ℤ) * regularElementaryRho b) := by
    simp only [unitaryPositionValue, mul_zpow, ← zpow_mul, Finset.prod_mul_distrib]
    rw [prod_zpow_eq_zpow_sum, regularRho_eq, Finset.mul_sum]
    simp only [s, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_assoc]
  rw [sphericalSectionWeight, sqrt_natCast_pow, Complex.ofReal_pow, ← hs]
  simp only [← Units.val_zpow_eq_zpow_val, ← Units.coe_prod, he, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, mul_neg, zpow_neg]
  rw [mul_left_comm, inv_mul_cancel, mul_one]

/-- Evaluation of the norm character as the product of normalized spherical sections
with the eigenvalue tuples in the definition of unramified base change. -/
theorem unitaryNormCharacter_sectionWeights (b : Exponents K (r + 1) p) :
    (unitaryNormCharacter c ξ (Multiplicative.ofAdd b) : ℂ) =
      ∏ w : W, sphericalSectionWeight (p ^ inertiaDegree w)
        (unitaryPositionValue c (complexSqrtPrime P) ξ w) (b w) := by
  rw [unitaryNormCharacter_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun w _ => (unitaryPosition_sectionWeight c ξ w (b w)).symm

end Langlands.Shimura.UnitaryFundamentalLemma
