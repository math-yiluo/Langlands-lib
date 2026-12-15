import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPComparisonUnit
/-! # Frobenius and pairing factors in the regular commutant -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal
open AlgebraInvolution hiding map_mul
namespace VirtualWitt
open private KottwitzTriple.adjoint_intertwiner from Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayHodge
open private VirtualForms.lift_commuting_unit from Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {p : ℕ} [Fact p.Prime] {r : ℕ}
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
variable (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "N" => t.norm (τ) r
variable [Module.Finite ℚ A] (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r
    (U.embedding.restrictScalars ℚ))
local notation "w" => t.normConjugator U hm
local notation "F" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "g" => (R).underlyingUnit t.rational
local notation "G" => (1 : J) ⊗ₜ[ℚ] (g).val
local notation "P" => virtualPhi U t.delta
local notation "s" => (R).baseChange J

private theorem commute_returned_phi : Commute (P (w).inv * (w).val) (G) := by
  let γ := ((R).diagonalPoints J t.rational).val.1
  have hg : γ.val = G := rfl
  have h₀ : (G) * ((P)^[r] (w).inv) = (w).inv := by
    have h := t.normConjugator_period U hm (w).inv
    rw [Units.inv_val, ← hg] at h
    have hv : (P)^[r] (w).inv * (w).val = γ.inv := by
      rw [← mul_one ((P)^[r] _ * _), ← γ.val_inv, ← mul_assoc, h, one_mul]
    rw [← hg]
    apply (w).isUnit.mul_right_cancel
    rw [mul_assoc, hv, γ.val_inv, Units.inv_val]
  have h₁ : ∀ x, P (G * x) = G * P x := by
    intro x
    unfold virtualPhi
    rw [map_mul, changeCoefficients_tmul, _root_.map_one, mul_assoc]
  change P (w).inv * (w).val * G = G * (P (w).inv * (w).val)
  conv_lhs => lhs; lhs; rw [← h₀, h₁]
  rw [mul_assoc, mul_assoc, ← mul_assoc (P _), ← Function.iterate_succ_apply' (P) r (w).inv,
    Function.iterate_succ_apply, t.normConjugator_period U hm]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem commute_returned_pair : Commute ((w).inv * s (w).inv) (G) := by
  have hv : G * (w).inv = (w).inv * (N).val.1.val := by
    rw [← one_mul ((G) * _), ← (w).inv_val, mul_assoc, ← mul_assoc (w).val,
      t.normConjugator_mul U hm, mul_assoc, Units.val_inv, mul_one]
  have hs : s (G) * (w).inv = (w).inv * s (N).val.1.val :=
    KottwitzTriple.adjoint_intertwiner (s) ((R).diagonalPoints J t.rational)
      (N) (w)⁻¹ (Units.ext (t.matching_norm_multiplier U hm).symm) hv
  have ht := congrArg (s) hs
  rw [apply_mul, apply_mul, (s).involutive, (s).involutive] at ht
  change (w).inv * s (w).inv * (G) = (G) * ((w).inv * s (w).inv)
  rw [mul_assoc, ht, ← mul_assoc, ← hv, mul_assoc]

/-- The two factors appearing after return by the norm conjugator, expressed
as units in the scalar extension of the generated field. -/
structure ReturnedFactors where
  frob : (J ⊗[ℚ] F)ˣ
  pair : (J ⊗[ℚ] F)ˣ
  frob_eq : j frob.val = P (w).inv * (w).val
  pair_eq : j pair.val = (w).inv * s (w).inv

theorem ReturnedFactors.nonempty (hD : D.IsDivision) (hreg : IsRegularRational D t.rational) :
    Nonempty (ReturnedFactors U t hm) := by
  let b := Units.map (changeCoefficients (A := A) (τ).toAlgHom).toMonoidHom (w)⁻¹ *
    t.delta.val.1⁻¹ * (w)
  let a := (w)⁻¹ * (s).units (w)⁻¹
  obtain ⟨u, hu⟩ := (VirtualForms.lift_commuting_unit D t.rational hD J hreg b
    (commute_returned_phi U t hm)).2
  obtain ⟨v, hv⟩ := (VirtualForms.lift_commuting_unit D t.rational hD J hreg a
    (commute_returned_pair U t hm)).2
  exact ⟨⟨u, v, hu, hv⟩⟩

/-- The factor for the form is fixed by conjugation on the generated field. -/
theorem ReturnedFactors.pair_fixed (hD : D.IsDivision) (a : ReturnedFactors U t hm) :
    letI := D.similitudeSubfieldField t.rational hD
    Algebra.TensorProduct.map (AlgHom.id J J)
      (VirtualChange.conjugation D t.rational hD) a.pair.val = a.pair.val := by
  let := D.similitudeSubfieldField t.rational hD
  let c := Algebra.TensorProduct.map (AlgHom.id J J) (VirtualChange.conjugation D t.rational hD)
  have hc (z : J ⊗[ℚ] F) : j (c z) = s (j z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r x => rw [VirtualForms.inclusion_tmul, baseChange_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, apply_add, hx, hy]
  apply inclusion_injective U t
  change j (c a.pair.val) = _
  rw [hc, a.pair_eq, apply_mul, (s).involutive]

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
