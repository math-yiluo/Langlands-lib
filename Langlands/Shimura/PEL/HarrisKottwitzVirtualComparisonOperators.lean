import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonSpace
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittUnramified
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealization

/-! # The two Frobenius operators in the virtual comparison -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    [IsScalarTower ℚ K A] {p : ℕ} [Fact p.Prime] {r : ℕ}

namespace VirtualWitt

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

open AlgebraInvolution (changeCoefficients changeCoefficients_scalar changeCoefficients_tmul
  changeCoefficients_comp changeCoefficients_id)

variable (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
variable (δ : D.rationalInvolution.Points U.field.Carrier)

/-- The arithmetic Frobenius followed by inverse right multiplication. -/
def phiLinear : V →ₛₗ[U.frobenius.toRingEquiv.toRingHom] V where
  toFun := virtualPhi U δ
  map_add' x y := by unfold virtualPhi; rw [map_add, add_mul]
  map_smul' a x := by
    unfold virtualPhi
    rw [Algebra.smul_def, map_mul, changeCoefficients_scalar, mul_assoc, Algebra.smul_def]
    rfl

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem phiLinear_surjective : Function.Surjective (phiLinear U δ) := by
  let τ := U.frobenius.restrictScalars ℚ
  intro x
  refine ⟨changeCoefficients τ.symm.toAlgHom (x * δ.val.1.val), ?_⟩
  change changeCoefficients τ.toAlgHom _ * δ.val.1.inv = _
  rw [← AlgHom.comp_apply, ← changeCoefficients_comp,
    show τ.toAlgHom.comp τ.symm.toAlgHom = AlgHom.id ℚ J by ext a; exact τ.apply_symm_apply a,
    changeCoefficients_id, AlgHom.id_apply, mul_assoc, δ.val.1.val_inv, mul_one]

variable {k : Type} [Field k] [IsAlgClosed k]
    {B : AbelianScheme (Spec (CommRingCat.of k))} (Δ : VirtualDieudonne p k)
    (action : A →ₐ[ℚ] End0 B) (π : End0 B)
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)

/-- Comparison data for the prescribed twisted operator and the realization
of the actual abelian scheme with its endomorphisms. -/
def operators :
    letI := Δ.charP
    letI := Δ.perfect
    letI := (unramified U k).embedding.toAlgebra
    Comparison J QW V (M).RationalSpace A r := by
  letI := Δ.charP
  letI := Δ.perfect
  letI := (unramified U k).embedding.toAlgebra
  exact {
    τ := U.frobenius.toRingEquiv
    σ := WittVector.FractionRing.frobenius p k
    compat := fun a => ((unramified U k).equivariant a).symm
    Φ := phiLinear U δ
    F := (M).rationalFrobenius
    ontoΦ := phiLinear_surjective U δ
    ontoF := fun x => ⟨(M).rationalVerschiebung ((p : QW)⁻¹ • x), by
      rw [DieudonneModule.rationalFV, smul_inv_smul₀ (WittVector.FractionRing.p_nonzero p k)]⟩
    π := Δ.pull p k B B π.asHom
    left := fun a x => (1 ⊗ₜ[ℚ] a) * x
    right := fun a => Δ.pull p k B B (action a).asHom
    commπ := Δ.realization.rationalMap_intertwines (virtualTowerMap p k (X := B) (Y := B) π.asHom)
    commΦ := fun a x => by
      change virtualPhi U δ ((1 ⊗ₜ[ℚ] a) * x) = (1 ⊗ₜ[ℚ] a) * virtualPhi U δ x
      unfold virtualPhi
      rw [map_mul, changeCoefficients_tmul, map_one, mul_assoc]
    commF := fun a => Δ.realization.rationalMap_intertwines
      (virtualTowerMap p k (X := B) (Y := B) (action a).asHom) }

omit [IsAlgClosed k] in
/-- The period map is invertible when it comes from a rational automorphism. -/
theorem pull_bijective (e : Rationalization.of B ≅ Rationalization.of B) :
    letI := Δ.charP
    letI := Δ.perfect
    Function.Bijective (Δ.pull p k B B e.hom) := by
  let := Δ.charP
  let := Δ.perfect
  exact (Δ.realization.rationalIso (G := B.pDivisibleGroup p) (H := B.pDivisibleGroup p)
    ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).mapIso e)).toLinearEquiv.bijective

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
