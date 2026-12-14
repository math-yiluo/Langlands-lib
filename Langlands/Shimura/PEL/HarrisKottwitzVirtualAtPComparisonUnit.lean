import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonFixed
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHodgeLaw
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayHodge

/-! # Local comparison unit of a descended form -/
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

/-- Write a pairing in the coordinates where the rational entry acts. -/
def returnedForm {J V : Type} [Field J] [Ring V] [Algebra J V] (w : Vˣ)
    (B : LinearMap.BilinForm J V) : LinearMap.BilinForm J V :=
  B.compl₁₂ ((w⁻¹).mulRightLinearEquiv J) ((w⁻¹).mulRightLinearEquiv J)

theorem returnedForm_apply {J V : Type} [Field J] [Ring V] [Algebra J V] (w : Vˣ)
    (B : LinearMap.BilinForm J V) (x y : V) : returnedForm w B x y = B (x * w.inv) (y * w.inv) := rfl

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {r : ℕ}
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "N" => t.norm (τ) r
local notation "μ" => (((R).multiplier t.rational).val : J)
local notation "ν" => Points.multiplier (R) J
variable [Module.Finite ℚ A] (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r
    (U.embedding.restrictScalars ℚ))
local notation "w" => t.normConjugator U hm
local notation "F" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "g" => (R).underlyingUnit t.rational
local notation "G" => (1 : J) ⊗ₜ[ℚ] (g).val
local notation "H'" => returnedForm (w) (H)

omit [IsScalarTower ℚ K A] in
private theorem hodge_returned_right (x y : V) :
    H' (x * G) y = H' x (y * (1 ⊗ₜ[ℚ] (R) (g).val)) := by
  have hv : G * (w).inv = (w).inv * (N).val.1.val := by
    rw [← one_mul ((G) * _), ← (w).inv_val, mul_assoc, ← mul_assoc (w).val,
      t.normConjugator_mul U hm, mul_assoc, Units.val_inv, mul_one]
  have hs : (1 ⊗ₜ[ℚ] (R) (g).val) * (w).inv = (w).inv * (R).baseChange J (N).val.1.val := by
    rw [← AlgebraInvolution.baseChange_tmul]
    exact KottwitzTriple.adjoint_intertwiner ((R).baseChange J) ((R).diagonalPoints J t.rational)
      (N) (w)⁻¹ (Units.ext (t.matching_norm_multiplier U hm).symm) hv
  rw [returnedForm_apply, returnedForm_apply, mul_assoc, mul_assoc, hv, hs, ← mul_assoc,
    ← mul_assoc, harrisHodgePELFormBaseChange_right]

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
theorem inclusion_injective : Function.Injective (j) := by
  let f := (RingHom.toRatAlgHom (F).val.toRingHom).toLinearMap
  have h : (j).toLinearMap.restrictScalars ℚ = f.lTensor J := by
    apply TensorProduct.ext'
    intro a b
    rfl
  have hi : Function.Injective f := fun _ _ he => Subtype.ext he
  exact show Function.Injective ((j).toLinearMap.restrictScalars ℚ) from by
    rw [h]; exact Module.Flat.lTensor_preserves_injective_linearMap _ hi

/-- Comparison with the Hodge form over the unramified field descends
to an involution-fixed unit over the base local field. -/
theorem exists_local_unit (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (B : LinearMap.BilinForm J V) [B.IsPerfPair] (hb : B.IsAlt)
    (hl : ∀ a x y, B (a * x) y = B x
      ((D.harrisHodgePELAlgebra C).rationalInvolution.baseChange J a * y))
    (hr : ∀ a : F, ∀ x y, returnedForm (w) B (x * (1 ⊗ₜ[ℚ] (a : A))) y =
      returnedForm (w) B x (y * (1 ⊗ₜ[ℚ] (R) (a : A))))
    (hB : ∀ x y, (ν t.delta).val * B (virtualPhi U t.delta x) (virtualPhi U t.delta y) =
      U.frobenius (B x y))
    (hc : ∀ (a : F) x, virtualPhi U t.delta (translatedAction (w) (j) (1 ⊗ₜ[ℚ] a) x) =
      translatedAction (w) (j) (1 ⊗ₜ[ℚ] a) (virtualPhi U t.delta x)) :
    letI := D.similitudeSubfieldField t.rational hD
    ∃ z : (ℚ_[p] ⊗[ℚ] F)ˣ, Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p])
      (VirtualChange.conjugation D t.rational hD) z.val = z.val ∧
      ∀ x y, B x (translatedAction (w) (j) (enlarge J z.val) y) = H x y := by
  let := D.similitudeSubfieldField t.rational hD
  let : (H).IsPerfPair := VirtualForms.perfect_baseChange _ (D.harrisHodgePELForm_nondegenerate C)
  let : (H').IsPerfPair := by unfold returnedForm; infer_instance
  let : (returnedForm (w) B).IsPerfPair := by unfold returnedForm; infer_instance
  obtain ⟨z, hz, he⟩ := VirtualForms.exists_fixed_unit D t.rational hD J (returnedForm (w) B)
    (H') hreg (fun x => hb (x * (w).inv))
    (fun x => D.harrisHodgePELFormBaseChange_isAlt C J (x * (w).inv)) (fun a =>
      ⟨(D.harrisHodgePELAlgebra C).rationalInvolution.baseChange J a, by
        intro x y
        rw [returnedForm_apply, returnedForm_apply, mul_assoc, mul_assoc, hl], by
        intro x y
        rw [returnedForm_apply, returnedForm_apply, mul_assoc, mul_assoc,
          harrisHodgePELFormBaseChange_left]⟩) hr (hodge_returned_right C U t hm)
  have hpair (x y : V) : B x (translatedAction (w) (j) z.val y) = H x y := by
    have h := he (x * (w).val) (y * (w).val)
    rw [returnedForm_apply, returnedForm_apply, mul_assoc x, mul_assoc y (w).val (w).inv,
      Units.val_inv, mul_one, mul_one] at h
    exact h
  have hH := KottwitzTriple.hodge_law C U t hm
  unfold KottwitzTriple.HasHodgeLaw at hH
  have hs := comparison_fixed (w) (j) (phiLinear U t.delta) (τ) (inclusion_injective U t)
    (fun _ => rfl) (phiLinear_surjective U t.delta) hc B (H) _ (ν t.delta).ne_zero hB hH.step z.val hpair
  obtain ⟨u, hu, hu'⟩ := exists_enlarge_unit U.cyclic _ z hs hz
  exact ⟨u, hu', by rw [hu]; exact hpair⟩

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
