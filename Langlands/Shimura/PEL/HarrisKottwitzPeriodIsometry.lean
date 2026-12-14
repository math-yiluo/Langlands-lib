import Langlands.Shimura.PEL.HarrisKottwitzPeriodPoint
import Langlands.Shimura.PEL.HarrisKottwitzPeriodFrobenius

/-! # Transport of descended dual Frobenius through a Harris isometry -/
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
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J

namespace CrystalPeriod
attribute [local instance] invF invF'
variable {Q S : Type} [Field Q] [Algebra U.field.Carrier Q] [AddCommGroup S] [Module Q S]
  {σ : Q ≃+* Q} {F : S ≃ₛₗ[σ.toRingHom] S} {π : S →ₗ[Q] S}
  {hJ : ∀ a : U.field.Carrier, σ^[r] (algebraMap U.field.Carrier Q a) = algebraMap U.field.Carrier Q a}
  {B : Module.Dual Q S →ₗ[Q] S} {d : Qˣ}
local notation "N" => fixedDual F π r hJ
local notation "ι" => algebraMap J Q

/-- Isometric coordinates on the descended dual space which realize the
left action by pullback. The action is specified on the original space. -/
structure PeriodIsometry (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r)
    [Algebra U.field.Carrier Q]
    {hJ : ∀ a : U.field.Carrier, σ^[r] (algebraMap U.field.Carrier Q a) = algebraMap U.field.Carrier Q a}
    (P : FixedForm F π r hJ B d) (a : A → S →ₗ[Q] S) where
  frame : (U.field.Carrier ⊗[ℚ] A) ≃ₗ[U.field.Carrier] fixedDual F π r hJ
  left : ∀ b x, (frame ((1 ⊗ₜ[ℚ] b) * x)).val = (frame x).val.comp (a b)
  pairing : ∀ x y, P.form (frame x) (frame y) = D.harrisHodgePELFormBaseChange C U.field.Carrier x y

namespace PeriodIsometry
variable {P : FixedForm F π r hJ B d} {a : A → S →ₗ[Q] S} (e : PeriodIsometry C U P a)
  (hc : Function.Commute F π)
  (he : ∀ z, algebraMap U.field.Carrier Q (U.frobenius z) = σ (algebraMap U.field.Carrier Q z))
  (ha : ∀ b, Function.Commute F (a b))
  (hF : ∀ l : Module.Dual Q S, F (B l) = (p : Q) • B (dualF F l))
  (c : U.field.Carrier) (hc' : algebraMap U.field.Carrier Q c = d.val / σ d.val)
  (hm : (p : U.field.Carrier) * c ≠ 0)
local notation "Φ" => fixedF F π r hJ hc

/-- The descended Frobenius in isometric coordinates. -/
def transport : V →+ V where
  toFun x := e.frame.symm ((Φ) (e.frame x))
  map_zero' := by
    rw [map_zero, show (Φ) 0 = 0 from Subtype.ext (map_zero (dualF F)), map_zero]
  map_add' x y := by
    have hadd (u v : N) : (Φ) (u + v) = (Φ) u + (Φ) v :=
      Subtype.ext (map_add (dualF F) u.val v.val)
    rw [map_add, hadd, map_add]

omit [IsScalarTower ℚ K A] in
theorem frame_transport (x : V) : e.frame (e.transport hc x) = (Φ) (e.frame x) :=
  e.frame.apply_symm_apply _

/-- The multiplier of the inverse-opposite point is `p * c`, where `c`
accounts for the normalization of the period form. -/
def operator : PeriodOperator C U where
  op := e.transport hc
  bijective := e.frame.symm.bijective.comp ((fixedF_bijective F π r hJ hc).comp e.frame.bijective)
  semi z x := by
    apply e.frame.injective
    rw [e.frame_transport, map_smul, map_smul, e.frame_transport]
    exact fixedF_semilinear F π r hJ hc U.frobenius.toRingEquiv he z _
  left b x := by
    apply e.frame.injective
    apply Subtype.ext
    rw [e.frame_transport, e.left, e.frame_transport]
    change dualF F (e.frame _).val = (dualF F (e.frame x).val).comp (a b)
    rw [e.left, dualF_commute F _ (ha b)]
  scalar := Units.mk0 _ hm
  pairing x y := by
    rw [← e.pairing, ← e.pairing, e.frame_transport, e.frame_transport]
    exact P.step hc p hF U.frobenius.toRingEquiv he c hc' (e.frame x) (e.frame y)

local notation "δ" => (e.operator hc he ha hF c hc' hm).point

omit [IsScalarTower ℚ K A] in
theorem frame_phi (x : V) : e.frame (virtualPhi U δ x) = (Φ) (e.frame x) := by
  rw [PeriodOperator.point_phi]
  exact e.frame_transport hc x

omit [IsScalarTower ℚ K A] in
theorem frame_period (x : V) : (e.frame ((virtualPhi U δ)^[r] x)).val.comp π = (e.frame x).val := by
  have h : Function.Semiconj e.frame (virtualPhi U δ) (Φ) := e.frame_phi hc he ha hF c hc' hm
  rw [h.iterate_right r x, fixedF_period]

end PeriodIsometry
end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
