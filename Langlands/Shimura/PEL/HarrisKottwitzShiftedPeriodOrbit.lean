import Langlands.Shimura.PEL.HarrisKottwitzMarkingShift
import Langlands.Shimura.PEL.HarrisKottwitzTraitTestClass
import Langlands.Shimura.PEL.HarrisKottwitzPeriodRightOrder

/-! # The level orbit of a shifted period lattice -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime]
open scoped TensorProduct KottwitzLocal
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
variable
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

open CrystalPeriod HarrisKottwitzPrimeLocalTuple
local notation "G" => T.ExtensionPoints
local notation "J" => T.extension.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "O" => virtualIntegers T.extension
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
local notation "Λ" => periodReference T.extension Dat

/-- The vectors integral in coordinates translated by the inverse of `x`. -/
def periodTranslate (Dat : HarrisKottwitzPrimeLocalDatum D C p) (x : G) : Submodule O V :=
  (periodReference T.extension Dat).comap ((LinearMap.mulRight J x.val.1.val).restrictScalars O)

theorem mem_periodTranslate_mul (d x : G) (u : V) :
    u ∈ periodTranslate c T Dat (d * x) ↔ u * d.val.1.val ∈ periodTranslate c T Dat x := by
  change u * (d.val.1.val * x.val.1.val) ∈ Λ ↔ u * d.val.1.val * x.val.1.val ∈ Λ
  rw [mul_assoc]

variable [Module.Finite ℚ A] [IsCMField K]
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)

include he in
private theorem periodTranslate_le_iff (x y : G) :
    periodTranslate c T Dat x ≤ periodTranslate c T Dat y ↔ (x⁻¹ * y).val.1.val ∈ testOrder T := by
  rw [← periodRightOrder_eq T Kp he]
  change (∀ ⦃u : V⦄, u * x.val.1.val ∈ Λ → u * y.val.1.val ∈ Λ) ↔
    ∀ u : V, u ∈ Λ → u * (x.val.1.inv * y.val.1.val) ∈ Λ
  constructor
  · intro h u hu
    rw [← mul_assoc]
    apply h
    rwa [mul_assoc, x.val.1.inv_val, mul_one]
  · intro h u hu
    have hy := h _ hu
    rwa [← mul_assoc, mul_assoc u x.val.1.val, x.val.1.val_inv, mul_one] at hy

include he in
/-- The right order detects equality of translates by the two inclusions. -/
theorem periodTranslate_eq_iff (x y : G) :
    periodTranslate c T Dat x = periodTranslate c T Dat y ↔ x⁻¹ * y ∈ T.extensionSubgroup := by
  rw [le_antisymm_iff, periodTranslate_le_iff c T Kp he, periodTranslate_le_iff c T Kp he,
    show y⁻¹ * x = (x⁻¹ * y)⁻¹ by group]
  rfl

theorem markingBack_level_iff (δ d x y : G) (hd : d * δ = δ * T.twist d) (s : ℕ) :
    (d * (markingBack c T δ)^[s] x)⁻¹ * (markingBack c T δ)^[s] y ∈ T.extensionSubgroup ↔
      (d * x)⁻¹ * y ∈ T.extensionSubgroup := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← twist_mem_level_iff T]
    refine Iff.trans ?_ ih
    generalize (markingBack c T δ)^[s] x = a
    generalize (markingBack c T δ)^[s] y = b
    have e : δ * T.twist (d * markingBack c T δ a) = d * a := by
      rw [map_mul, ← mul_assoc, ← hd, mul_assoc, markingBack_step]
    rw [map_mul, map_inv, ← inv_mul_cancel_left δ (T.twist (markingBack c T δ b))]
    rw [← mul_assoc, ← mul_inv_rev, e, markingBack_step]

include he in
/-- The crystalline level condition after a twisted centralizer action
is exactly the comparison of the shifted integral loci. -/
theorem shifted_periodTranslate_iff (δ d x y : G) (hd : d * δ = δ * T.twist d) (s : ℕ) :
    (d * x)⁻¹ * y ∈ T.extensionSubgroup ↔ ∀ u : V,
      u * d.val.1.val ∈ periodTranslate c T Dat ((markingBack c T δ)^[s] x) ↔
      u ∈ periodTranslate c T Dat ((markingBack c T δ)^[s] y) := by
  rw [← markingBack_level_iff c T δ d x y hd s, ← periodTranslate_eq_iff c T Kp he,
    Submodule.ext_iff]
  exact forall_congr' fun u => iff_congr (mem_periodTranslate_mul c T _ _ u) Iff.rfl

end Langlands.Shimura.PEL.KottwitzPointCount
