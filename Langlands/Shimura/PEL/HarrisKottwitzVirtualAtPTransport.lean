import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutant

/-! # Transport of a local virtual change at the prime of reduction -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {B : AbelianScheme (Spec (CommRingCat.of k))} (Δ : VirtualDieudonne p k)
    {F : Type} [CommRing F] [Algebra ℚ F] (ρ : F →+* End0 B)

local notation "G" => B.pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace

/-- The automorphism induced by a local commutant unit. -/
def localReframe (z : (ℚ_[p] ⊗[ℚ] F)ˣ) :
    letI := Δ.charP
    letI := Δ.perfect
    S ≃ₗ[QW] S := by
  letI := Δ.charP
  letI := Δ.perfect
  let f := localPullAction Δ ρ
  exact LinearEquiv.ofLinearMap (f z.val) (f (↑z⁻¹))
    (by change f z.val * f (↑z⁻¹) = 1; rw [← map_mul, Units.mul_inv, map_one])
    (by change f (↑z⁻¹) * f z.val = 1; rw [← map_mul, Units.inv_mul, map_one])

end VirtualDatum

open VirtualDatum
namespace VirtualReference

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
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    (Z : VirtualReference C P v r hAway γ)

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

local notation "κ" => LocalResidueClosure v.1
local notation "QW" => FractionRing (WittVector p κ)

/-- Local equivalence at `p` preserves matching after any nonzero rational scaling. -/
theorem matchesAtP_of_equivalent (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hc : HarrisKottwitzVirtualChangeCommutantStatement D γ hD)
    {U : FrobeniusExtension.{0} p r} {δ : D.rationalInvolution.Points U.field.Carrier}
    {Δ : VirtualDieudonne p κ} {b b' : VirtualChange (D := D) γ}
    (hb : b.Equivalent ℚ_[p] b') (hm : Z.X.MatchesAtP U Δ δ (Z.ρ b'.val.val))
    (q : ℚˣ) : Z.X.MatchesAtP U Δ δ ((q : ℚ) • Z.ρ b.val.val) := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField γ hD
  obtain ⟨a, z, hz⟩ := hc hreg ℚ_[p] b b' hb
  let j := DieudonneModule.padicToWittFraction p κ
  let : CharZero QW := charZero_of_injective_ringHom j.injective
  let c : QWˣ := Units.map (algebraMap ℚ QW) q * (Units.map j a)⁻¹
  have hinter (x : D.similitudeSubfield γ) := (Z.commutant (Z.ρ x)).mp ⟨x, rfl⟩
  unfold MatchesAtP at hm ⊢
  refine IsVirtualFrame.transport hm (localReframe Δ Z.ρ z) c ?_ ?_ ?_ ?_
  · intro x
    exact localPullAction_commute Δ Z.ρ z.val (Z.X.action x).asHom (fun t => (hinter t).2 x)
  · exact localPullAction_frobenius Δ Z.ρ z.val
  · intro x
    exact (localPullAction_commute Δ Z.ρ z.val Z.X.frobenius.asHom
      (fun t => (hinter t).1) x).symm
  · intro i hi φ
    have H := localPullAction_norm Δ Z.ρ i Z.X.polarization (VirtualChange.conjugation D γ hD)
      hi (fun x => Z.adjoint _ x (D.involution.involutive x.val)) b.val.val b'.val.val a.val z.val hz φ
    have hq : Z.X.changeForm ((q : ℚ) • Z.ρ b.val.val) = (q : ℚ) • Z.X.changeForm (Z.ρ b.val.val) := by
      unfold changeForm
      rw [CategoryTheory.End.smul_asHom, map_smul, LinearMap.smul_apply]
    rw [hq]
    unfold changeForm
    rw [H, smul_smul]
    have he : c.val * j a.val = ((q : ℚ) : QW) := by
      let a₀ : QWˣ := Units.map j a
      change (((q : ℚ) : QW) * (a₀⁻¹).val) * a₀.val = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [he]
    unfold frameOperator
    rw [Δ.pull_smul, LinearMap.smul_comp, LinearMap.smul_apply, map_smul]
    rfl

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
