import Langlands.Shimura.PEL.HarrisKottwitzMarkingLattice
import Langlands.Shimura.PEL.HarrisKottwitzMarkingFrames
import Langlands.Shimura.PEL.HarrisKottwitzPeriodReference
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePolarization

/-! # Changing crystalline coordinates and recovering a reference lattice -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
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
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}

namespace VirtualDatum.CrystalFrame

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {d : ℕ} {U : FrobeniusExtension.{0} p d}
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B}
  {Δ : VirtualDieudonne p k}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
local notation "R" => D.rationalInvolution
local notation "tw" => (R).pointsMap (U.frobenius.toAlgHom.restrictScalars ℚ)
local notation "ψ" => D.harrisHodgePELFormBaseChange C J

variable {δ : D.rationalInvolution.Points U.field.Carrier}
  {action₀ : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}
  (e : CrystalFrame (C := C) U B Y Δ δ action₀ π μ) (y : D.rationalInvolution.Points U.field.Carrier)

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem phi_right (x : V) :
    virtualPhi U (y⁻¹ * δ * tw y) x * ((y⁻¹).val.1 : V) =
    virtualPhi U δ (x * ((y⁻¹).val.1 : V)) := by
  unfold virtualPhi
  rw [mul_inv_rev, mul_inv_rev, inv_inv, map_mul]
  let τ := AlgebraInvolution.changeCoefficients (A := A) (U.frobenius.restrictScalars ℚ).toAlgHom
  change τ x * (τ y.val.1.inv * (δ.val.1.inv * y.val.1.val)) * y.val.1.inv =
    τ x * τ y.val.1.inv * δ.val.1.inv
  simp only [mul_assoc, y.val.1.val_inv, mul_one]

omit [IsScalarTower ℚ K A] in
private theorem pairing_right (x z : V) :
    (ψ) (x * (y.val.1 : V)) (z * (y.val.1 : V)) = (y.val.2 : J) * (ψ) x z := by
  have hy := ((R).baseChange J).mem_similitudes_iff y.val |>.mp y.property
  rw [D.harrisHodgePELFormBaseChange_right C J, mul_assoc, hy, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Write a frame in coordinates in which the twisted operator is
`y⁻¹ δ σ(y)`. The comparison and polarization change by the inverse right action. -/
def rebase : CrystalFrame (C := C) U B Y Δ (y⁻¹ * δ * tw y) action₀ π μ where
  i := e.i
  ι := e.ι
  η := e.η.comp (AddMonoidHom.mulRight ((y⁻¹).val.1 : V))
  scale := e.scale * Units.map e.ι.toMonoidHom (y⁻¹).val.2
  weilDual := e.weilDual
  scalars := e.scalars
  sigma := e.sigma
  fixed := e.fixed
  inj := by
    intro x z h
    have he : x * y.val.1.inv = z * y.val.1.inv := e.inj h
    simpa only [mul_assoc, y.val.1.inv_val, mul_one] using congrArg (· * y.val.1.val) he
  span := by
    have h : Set.range (e.η.comp (AddMonoidHom.mulRight ((y⁻¹).val.1 : V))) = Set.range e.η := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
      · rintro _ ⟨x,rfl⟩
        refine ⟨x * y.val.1.val, ?_⟩
        change e.η (x * y.val.1.val * y.val.1.inv) = _
        rw [mul_assoc, y.val.1.val_inv, mul_one]
    rw [h, e.span]
  smul := by
    intro a x
    change e.η ((a • x) * y.val.1.inv) = _
    rw [smul_mul_assoc, e.smul]; rfl
  action := by
    intro a x z
    change e.η ((1 ⊗ₜ[ℚ] a) * x * y.val.1.inv) z = _
    rw [mul_assoc, e.action]; rfl
  phi := by
    intro x z
    change e.η (virtualPhi U (y⁻¹ * δ * tw y) x * ((y⁻¹).val.1 : V)) _ = _
    rw [phi_right, e.phi]; rfl
  descent := by
    intro x z
    have h := Function.Semiconj.iterate_right (f := fun t : V => t * ((y⁻¹).val.1 : V))
      (ga := virtualPhi U (y⁻¹ * δ * tw y)) (gb := virtualPhi U δ) (phi_right y) d x
    change e.η ((virtualPhi U (y⁻¹ * δ * tw y))^[d] x * ((y⁻¹).val.1 : V)) _ = _
    dsimp only at h
    rw [h, e.descent]; rfl
  pairing := by
    intro x z
    change e.η (x * ((y⁻¹).val.1 : V)) (frameOperator e.i μ (e.η (z * ((y⁻¹).val.1 : V)))) =
      ((e.scale : QW) * e.ι (y⁻¹).val.2) * e.ι ((ψ) x z)
    rw [e.pairing, pairing_right, map_mul, mul_assoc]

open CrystalPeriod
attribute [local instance] periodFraction periodDVR reference_lattice

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)

/-- The lattice in the rational Dieudonné module cut out by the frame. -/
def lattice : Submodule W S := markingLattice W e.η (periodReference U Dat)

/-- The polarization normalized by the frame scale identifies the lattice
with the integral functionals on it. -/
theorem lattice_spec (hμ : Y.IsRationalPolarization P μ) :
    MarkingLatticeSpec W e.η (periodReference U Dat)
      ((↑e.scale⁻¹ : QW) • frameOperator e.i μ) := by
  let : FiniteDimensional K A := D.finite
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  let : Module.IsTorsionFree (virtualIntegers U) J :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective _ J)
  let : Module.Free (virtualIntegers U) (periodReference U Dat) :=
    Submodule.IsLattice.free (K := J) (periodReference U Dat)
  refine markingLattice_spec W e.η (periodReference U Dat) e.ι
    (fun a => (periodInteger_iff U e.ι e.scalars a).symm) e.smul e.span (ψ)
    (D.harrisHodgePELFormBaseChange_nondegenerate C J)
    (D.harrisHodgePELFormBaseChange_isAlt C J) (reference_selfDual U) _ ?_ ?_
  · intro z
    obtain ⟨u,hu⟩ := (frameOperator_bijective (Δ := Δ) e.i μ hμ).surjective ((e.scale : QW) • z)
    exact ⟨u, by rw [LinearMap.smul_apply, hu, smul_smul, Units.inv_mul, one_smul]⟩
  · intro x z
    rw [LinearMap.smul_apply, map_smul, e.pairing, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]

/-- Evaluate in the old coordinates on the new integral lattice. -/
theorem rebase_recover (hμ : Y.IsRationalPolarization P μ) (x : V) :
    (∀ z ∈ (e.rebase y).lattice Dat, e.η x z ∈ (algebraMap W QW).range) ↔
      x * (y.val.1 : V) ∈ periodReference U Dat := by
  have h := ((e.rebase y).lattice_spec Dat hμ).recover (x * (y.val.1 : V))
  change (∀ z ∈ (e.rebase y).lattice Dat, e.η (x * y.val.1.val * y.val.1.inv) z ∈
    (algebraMap W QW).range) ↔ _ at h
  rwa [mul_assoc x y.val.1.val, y.val.1.val_inv, mul_one] at h

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
