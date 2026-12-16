import Langlands.Shimura.PEL.HarrisKottwitzMarkingCrystal
import Langlands.Shimura.PEL.HarrisKottwitzIntegralMarking
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAction
import Langlands.Shimura.PEL.HarrisKottwitzOrderPeriod

/-! # Integral period coordinates from the marked rational comparison -/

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

open CrystalPeriod
attribute [local instance] periodFraction periodDVR reference_lattice invF invF'

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)
  (m : IntegralMarking Δ B (e.lattice Dat))
local notation "X₁" => m.source
local notation "M₁" => Δ.realization.obj (m.source.pDivisibleGroup p)
local notation "F₁" => crystalF M₁
local notation "U₁" => (pullEquiv Δ m.iso).symm
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "Φ" => virtualPhi U δ

/-- The old frame evaluated on the inverse pullback of vectors at the source. -/
def markedDual (x : V) : Module.Dual QW (M₁).RationalSpace :=
  (e.η x).comp (U₁).toLinearMap

theorem markedDual_phi (x : V) :
    e.markedDual Dat m ((Φ) x) = dualF F₁ (e.markedDual Dat m x) := by
  apply LinearMap.ext; intro z
  obtain ⟨v, rfl⟩ := (F₁).surjective z
  rw [dualF_eval]
  have he : Function.Semiconj (U₁) (F₁) (M).rationalFrobenius := by
    intro z
    exact (Δ.realization.rationalMap_intertwines
      (virtualTowerMap p k (X := B) (Y := X₁) m.iso.inv) z).symm
  change e.η ((Φ) x) ((U₁) ((F₁) v)) = σ (e.η x ((U₁) v))
  rw [he v, e.phi]

variable (u : End0 m.source)
local notation "π₁" => Δ.pull p k (X₁) (X₁) u.asHom
variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
  (hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[d]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a)
local notation "D₁" => fixedDual F₁ π₁ d hJ

theorem markedDual_mem (hu : u = rationalEndConj m.iso π) (x : V) :
    e.markedDual Dat m x ∈ D₁ := by
  have he : Function.Semiconj (e.markedDual Dat m) (Φ) (dualF F₁) := e.markedDual_phi Dat m
  change ((dualF F₁)^[d] (e.markedDual Dat m x)).comp (π₁) = _
  rw [← he.iterate_right d x]
  have hi := m.intertwine π.asHom u.asHom (by rw [hu]; exact rationalEndConj_intertwine_inv _ _)
  apply LinearMap.ext; intro z
  change e.η ((Φ)^[d] x) ((U₁) ((π₁) z)) = e.η x ((U₁) z)
  rw [hi z, e.descent]

variable (hι : e.ι = algebraMap U.field.Carrier (FractionRing (WittVector p k)))
  (hu : u = rationalEndConj m.iso π)

/-- Period coordinates at the source of the marking. -/
def markedFixed (hι : e.ι = algebraMap J QW) (hu : u = rationalEndConj m.iso π) :
    V →ₗ[J] D₁ where
  toFun x := ⟨e.markedDual Dat m x, e.markedDual_mem Dat m u hJ hu x⟩
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext; intro z
    change e.η (x + y) ((U₁) z) = e.η x ((U₁) z) + e.η y ((U₁) z)
    rw [map_add, LinearMap.add_apply]
  map_smul' a x := by
    apply Subtype.ext
    apply LinearMap.ext; intro z
    change e.η (a • x) ((U₁) z) = a • e.η x ((U₁) z)
    rw [e.smul, hι, LinearMap.smul_apply, algebraMap_smul]

variable [IsAlgClosed k] {I : Type} [Fintype I] [DecidableEq I]
  (b : Module.Basis I (WittVector p k) (Δ.realization.obj (m.source.pDivisibleGroup p)).X)
  (hfix : ∀ z : FractionRing (WittVector p k), (WittVector.FractionRing.frobenius p k)^[d] z = z →
     ∃ a : U.field.Carrier, algebraMap U.field.Carrier (FractionRing (WittVector p k)) a = z)
  (hb : ∀ i, (Δ.realization.obj (m.source.pDivisibleGroup p)).rationalFrobenius^[d]
    (b.baseChange (FractionRing (WittVector p k)) i) = Δ.pull p k m.source m.source u.asHom
      (b.baseChange (FractionRing (WittVector p k)) i))
  (hdim : HarrisTaylor.PrescribedRelativeDimension E m.source n)

include hfix hb hdim in
theorem markedFixed_bijective : Function.Bijective (e.markedFixed Dat m u hJ hι hu) := by
  have hinj : Function.Injective (e.markedFixed Dat m u hJ hι hu) := by
    intro x y hxy
    apply e.inj
    apply LinearMap.ext; intro z
    obtain ⟨v, rfl⟩ := (U₁).surjective z
    exact DFunLike.congr_fun (congrArg Subtype.val hxy) v
  let c := fixedBasis F₁ (π₁) d hJ (b.baseChange QW) hb hfix
  let : FiniteDimensional J D₁ := Module.Finite.of_basis c
  let : FiniteDimensional K A := D.finite
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  have hd : Module.finrank J V = Module.finrank J D₁ := by
    rw [Module.finrank_baseChange, Module.finrank_eq_card_basis c, ← Module.finrank_eq_card_basis b,
      HarrisTaylor.harris_algebra_finrank D]
    exact (Δ.realization.finrank_eq_height _ _ ((X₁).pDivisibleGroup_hasHeight p hdim)).symm
  have hsur := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := J) («V» := V) (V₂ := ↥(D₁))
    hd (f := e.markedFixed Dat m u hJ hι hu)
  exact ⟨hinj, hsur.mp hinj⟩

/-- An order action realizing the conjugate action gives the required integral period
comparison, without assuming any determinant condition. -/
def orderPeriod (hμ : Y.IsRationalPolarization P μ)
    (α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p (X₁))
    (hα : ∀ z : Dat.order, endPToEnd0 p (X₁) (α z) = rationalEndConj m.iso (action₀ z)) :
    OrderPeriod Dat (X₁) α Δ U u hJ where
  point := δ
  frame := LinearEquiv.ofBijective _ (e.markedFixed_bijective Dat m u hJ hι hu b hfix hb hdim)
  left z x v := by
    have h := m.intertwine (action₀ z).asHom (homPToHom0 p (X₁) (X₁) (α z).asHom)
      (by
        change _ = comp0 _ _ _ m.iso.inv (endPToEnd0 p (X₁) (α z)).asHom
        rw [hα]
        exact rationalEndConj_intertwine_inv _ _)
    change e.η ((1 ⊗ₜ[ℚ] (z : A)) * x) ((U₁) (1 ⊗ₜ[W] v)) =
      e.η x ((U₁) (1 ⊗ₜ[W] (Δ.integralPull (α z).asHom v)))
    rw [e.action, ← h (1 ⊗ₜ[W] v), Δ.pull_homP, LinearMap.baseChange_tmul]
  phi := e.markedDual_phi Dat m
  integral x := ((e.lattice_spec Dat hμ).recover x).symm.trans (m.functional_iff (e.η x)).symm

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
