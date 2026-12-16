import Langlands.Shimura.PEL.HarrisKottwitzMarkingStability
import Langlands.Shimura.PEL.HarrisKottwitzMarkingScale
import Langlands.Shimura.PEL.HarrisKottwitzIntegralMarking
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAction
import Langlands.Geometry.FormalGroup.DieudonneIntegralReflectionProof
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocalReflectionProof

/-! # The action on an integral marking and its adjoints -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000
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
  (e : CrystalFrame (C := C) U B Y Δ δ action₀ π μ)

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)
  (m : IntegralMarking Δ B (e.lattice Dat))
  (hs : e.LatticeStability Dat)
local notation "X₁" => m.source

include hs in
theorem markedEnd_exists (z : Dat.order) :
    ∃ g : HomP p (X₁) (X₁), homPToHom0 p (X₁) (X₁) g =
      (rationalEndConj m.iso (action₀ z)).asHom := by
  let f := (rationalEndConj m.iso (action₀ z)).asHom
  have hi := m.transport_order (action₀ z).asHom f
    (rationalEndConj_intertwine_inv m.iso (action₀ z)) (hs.order z z.property)
  obtain ⟨g,hg⟩ := DieudonneRealization.exists_ofHom_of_rationalMap_integral
    Δ.realization (virtualTowerMap p k (X := X₁) (Y := X₁) f) hi
  exact pDivisibleGroupPrimeLocalReflection p k (X₁) (X₁) f g hg

/-- The prime-local order action on the source of a marking of a stable lattice. -/
def markedAction : Dat.order →ₐ[PrimeLocalIntegers p] EndP p (X₁) :=
  orderActionOfPrimeLocal p Dat.order ((rationalEndConj m.iso).toAlgHom.comp action₀)
    (e.markedEnd_exists Dat m hs)

theorem markedAction_rational (z : Dat.order) :
    endPToEnd0 p (X₁) (e.markedAction Dat m hs z) = rationalEndConj m.iso (action₀ z) := by
  unfold markedAction
  rw [endPToEnd0_orderActionOfPrimeLocal]
  rfl

/-- The marked action is adjoint with respect to any lift of the normalized pullback. -/
theorem markedAction_rosati (Y' : DualWitness (X₁)) (pol : HomP p (X₁) (Y'.dual P))
    (hpol : homPToHom0 p _ _ pol = Y'.rationalPullback P Y m.iso.hom e.normalized)
    (hr : ∀ a : A, comp0 _ _ _ (action₀ a).asHom μ = comp0 _ _ _ μ
      (Y.rationalMap P Y (action₀ ((D.harrisHodgePELAlgebra C).involution a)).asHom))
    (z : Dat.order) :
    compP p _ _ _ (e.markedAction Dat m hs (Dat.orderInvolution z)).asHom pol =
      compP p _ _ _ pol (Y'.dualP P p Y' (e.markedAction Dat m hs z).asHom) := by
  apply rosatiP_of_rational p P Y' pol
  rw [e.markedAction_rational, e.markedAction_rational, hpol]
  apply rationalEndConj_rosati m.iso P Y' Y μ (↑(rationalScale e.scale).q⁻¹ : ℚ)
  have hz : (D.harrisHodgePELAlgebra C).involution (Dat.orderInvolution z : A) = z :=
    (D.harrisHodgePELAlgebra C).involution.involutive (z : A)
  have h := hr (Dat.orderInvolution z)
  rwa [hz] at h

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
