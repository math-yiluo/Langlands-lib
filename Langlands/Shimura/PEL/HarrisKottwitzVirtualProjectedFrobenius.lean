import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedFactors
import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedFrame

/-! # Frobenius on the field frame after projection -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualWitt
section
variable {J L V S : Type} [Field J] [Field L] [Algebra J L] [Ring V] [Algebra J V]
    [AddCommGroup S] [Module L S] (w : Vˣ) (η : V →ₗ[J] Module.Dual L S)

theorem returned_injective (hi : Function.Injective η) : Function.Injective (returned w η) :=
  hi.comp ((w⁻¹).mulRightLinearEquiv J).injective

theorem returned_range : Set.range (returned w η) = Set.range η := by
  change Set.range (η ∘ ((w⁻¹).mulRightLinearEquiv J)) = _
  rw [Set.range_comp, ((w⁻¹).mulRightLinearEquiv J).surjective.range_eq, Set.image_univ]

theorem returned_left (a : V) (T : S →ₗ[L] S) (ha : ∀ x y, η (a * x) y = η x (T y))
    (x : V) (y : S) : returned w η (a * x) y = returned w η x (T y) := by
  rw [returned_apply, returned_apply, mul_assoc, ha]

end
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

variable [Module.Finite ℚ A] (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r
    (U.embedding.restrictScalars ℚ))
local notation "w" => t.normConjugator U hm
local notation "F" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "P" => virtualPhi U t.delta

omit [IsScalarTower E K A]

/-- On rational field inputs, the returned frame has Frobenius factor
`a.frob`, transported from the norm conjugator. -/
theorem ReturnedFactors.frobenius (hD : D.IsDivision) (a : ReturnedFactors U t hm)
    {L S : Type} [Field L] [Algebra J L] [AddCommGroup S] [Module L S]
    (η : V →ₗ[J] Module.Dual L S) (φ : S → S) (σ : L → L)
    (hf : ∀ x y, η (P x) (φ y) = σ (η x y)) (m : F) (y : S) :
    returned (w) η (j (a.frob.val * (1 ⊗ₜ[ℚ] m))) (φ y) =
      σ (returned (w) η (j (1 ⊗ₜ[ℚ] m)) y) := by
  let := D.similitudeSubfieldField t.rational hD
  rw [returned_apply, returned_apply, ← hf, mul_comm a.frob.val, map_mul (j), a.frob_eq,
    mul_assoc, mul_assoc, Units.val_inv, mul_one, VirtualForms.inclusion_tmul]
  unfold virtualPhi
  rw [map_mul (AlgebraInvolution.changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom),
    AlgebraInvolution.changeCoefficients_tmul, map_one, mul_assoc]

section Project
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {X B : AbelianScheme (Spec (.of k))} (Δ : VirtualDieudonne p k) (π : Hom0 X B)
local notation "QW" => FractionRing (WittVector p k)
local notation "S" => (Δ.realization.obj (X.pDivisibleGroup p)).RationalSpace
local notation "T" => (Δ.realization.obj (B.pDivisibleGroup p)).RationalSpace
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "ΦX" => (Δ.realization.obj (X.pDivisibleGroup p)).rationalFrobenius
local notation "ΦB" => (Δ.realization.obj (B.pDivisibleGroup p)).rationalFrobenius
local notation "π'" => Δ.pull p k X B π

/-- Restrict the returned frame to the field and project along `π`. -/
def returnedProjection [Algebra J QW] (η : V →ₗ[J] Module.Dual QW S) :
    (J ⊗[ℚ] F) →ₗ[J] Module.Dual QW T :=
  ((π').dualMap.restrictScalars J).comp ((returned (w) η).comp (j).toLinearMap)

/-- The returned Frobenius identity survives precomposition with the
pullback along a rational morphism, in particular a diagonal projection. -/
theorem ReturnedFactors.projected_frobenius (hD : D.IsDivision) (a : ReturnedFactors U t hm)
    [Algebra J QW] (η : V →ₗ[J] Module.Dual QW S)
    (hf : ∀ x y, η (P x) (ΦX y) = σ (η x y)) (m : F) (y : T) :
    returnedProjection U t hm Δ π η (a.frob.val * (1 ⊗ₜ[ℚ] m)) (ΦB y) =
      σ (returnedProjection U t hm Δ π η (1 ⊗ₜ[ℚ] m) y) := by
  change returned (w) η (j (a.frob.val * (1 ⊗ₜ[ℚ] m))) (π' (ΦB y)) =
      σ (returned (w) η (j (1 ⊗ₜ[ℚ] m)) (π' y))
  have h : ΦX (π' y) = π' (ΦB y) :=
    Δ.realization.rationalMap_intertwines (virtualTowerMap p k (X := X) (Y := B) π) y
  rw [← h]
  exact a.frobenius U t hm hD η (ΦX) (σ) hf m _

end Project
end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
