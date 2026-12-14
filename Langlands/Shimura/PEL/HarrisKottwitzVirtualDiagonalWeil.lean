import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalTate
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalAway
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalFunctional

/-! # From the diagonal Weil pairing to the rational away frame -/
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
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 300000
open Langlands.GroupScheme.SU3Root VirtualAway
open Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped NumberField
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

local notation "σ" => D.rationalInvolution
local notation "a₀" => (σ).underlyingUnit t.rational
variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}

open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => (Af ⊗[ℚ] A)
local notation "S" => D.similitudeSubfield t.rational
local notation "κ" => LocalResidueClosure v.1
local notation "tw" => Γ((pt).left, ⊤)
local notation "starA" => (D.harrisHodgePELAlgebra C).involution

open VirtualAway
namespace VirtualReference

variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
local notation "act" => endAction pt hAway Z.X.abelian
local notation "pell" => framedForm P Z.X.dualWitness compatibility (traitAwayPoint v).hom
  hAway Z.X.polarization
local notation "MT" => GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
local notation "MU" => TateTwist.Divisibility.primeToFiniteAdeleModule tw hAway
local notation "j" => VirtualForms.inclusion D t.rational Af

variable (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
variable (I : RationalIdempotentImage (Z.diagonalEnd hD))
local notation "MI" => GroupScheme.Tate.primeToFiniteAdeleModule I.image.toGrp pt hAway
local notation "tm" => Tate.primeToFiniteAdeleHomMap pt hAway
local notation "weil" => awayAdelicWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  Z.X.dualWitness.hasDual Z.X.dualWitness.geometry Z.X.dualWitness.inverseBundle
  Z.X.dualWitness.evaluation compatibility pt Z.X.polarization hAway

/-- An equivariant frame of the diagonal summand with one rational row of
the polarization pairing after translation by `a`. -/
structure DiagonalWeilFrame (a : A) where
  frame : letI := MI; (Af ⊗[ℚ] S) ≃ₗ[Af] Tate.RationalAway I.image pt p
  twist : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af
  right : ∀ b : S, ∀ x, tm (Z.diagonalAction hD I b).asHom (frame x) = frame (x * (1 ⊗ₜ[ℚ] b))
  row : S →ₗ[ℚ] ℚ
  pairing : ∀ x : S, twist (weil (act (Z.X.action a) (tm I.j (frame 1)))
      (act (Z.X.action a) (tm I.j (frame (1 ⊗ₜ[ℚ] x))))) = algebraMap ℚ Af (row x)

private theorem regular_unit {R F : Type} [CommRing R] [Algebra ℚ R] [CommRing F] [Algebra ℚ F]
    (e : (R ⊗[ℚ] F) ≃ₗ[R] R ⊗[ℚ] F)
    (he : ∀ b : F, ∀ x, e (x * (1 ⊗ₜ[ℚ] b)) = e x * (1 ⊗ₜ[ℚ] b)) :
    ∃ z : (R ⊗[ℚ] F)ˣ, ∀ x, x * z.val = e x := by
  have hz (x : R ⊗[ℚ] F) : x * e 1 = e x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_mul, map_add, hx, hy]
    | tmul r b =>
      have hb := he b 1
      rw [one_mul] at hb
      rw [show r ⊗ₜ[ℚ] b = r • ((1 : R) ⊗ₜ[ℚ] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_mul_assoc, map_smul, hb, mul_comm]
  have hi := (hz (e.symm 1)).trans (e.apply_symm_apply 1)
  exact ⟨⟨e 1, e.symm 1, (mul_comm _ _).trans hi, hi⟩, hz⟩

omit [Module.Finite ℚ A] in
include hreg in
/-- Extend a chosen equivariant frame of the summand to a bimodule frame. -/
theorem extend_diagonal :
    letI := MI
    letI := MT
    ∀ ξ : (Af ⊗[ℚ] S) ≃ₗ[Af] Tate.RationalAway I.image pt p,
    (∀ b : S, ∀ x, tm (Z.diagonalAction hD I b).asHom (ξ x) = ξ (x * (1 ⊗ₜ[ℚ] b))) →
    ∃ η : V ≃ₗ[Af] Tate.RationalAway Z.X.abelian pt p,
      (∀ a x, act (Z.X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) ∧
      (∀ b : S, ∀ x, act (Z.ρ b) (η x) = η (x * (1 ⊗ₜ[ℚ] (b : A)))) ∧
      ∀ y, tm I.j (ξ y) = η (j y) := by
  let := MI
  let := MT
  let := D.similitudeSubfieldField t.rational hD
  intro ξ hξ
  obtain ⟨η, ha, hb⟩ := Z.tate
  obtain ⟨ξ₀, hi, hξ₀⟩ := Z.diagonalTate hD I hreg η ha hb
  let e := ξ.trans ξ₀.symm
  have he (b : S) (x) : e (x * (1 ⊗ₜ[ℚ] b)) = e x * (1 ⊗ₜ[ℚ] b) := by
    apply ξ₀.injective
    rw [← hξ₀]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hξ]
  obtain ⟨z, hz⟩ := regular_unit e he
  let k := Units.map (j).toMonoidHom z
  refine ⟨(k.mulRightLinearEquiv Af).trans η, fun a x => ?_, fun b x => ?_, fun y => ?_⟩
  · change act _ (η (x * k.val)) = η (((1 ⊗ₜ[ℚ] a) * x) * k.val)
    refine Eq.trans (ha a _) ?_
    rw [mul_assoc]
  · change act _ (η (x * j z.val)) = η (x * j (1 ⊗ₜ[ℚ] b) * j z.val)
    refine Eq.trans (hb b _) ?_
    rw [mul_assoc, mul_assoc, ← map_mul (j), mul_comm ((1 : Af) ⊗ₜ[ℚ] b), map_mul (j)]
    rfl
  · change tm I.j (ξ y) = η (j y * j z.val)
    rw [← map_mul, hz, ← hi]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

open private adjoint_frame VirtualReference.left_extend from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayComparison

include hreg in
/-- The diagonal pairing supplies a rational change of the away form. -/
theorem DiagonalWeilFrame.exists_rationalAwayFrame [Nontrivial (PrimeToFiniteAdeles p)] (a : A)
    (ha₀ : VirtualForms.diagonalFunctional D t.rational C a ≠ 0)
    (Q : DiagonalWeilFrame t Z compatibility hD I a) :
    ∃ b : VirtualChange (D := D) t.rational, Nonempty (RationalAwayFrame t Z compatibility b) ∧
      ∀ x : S, Q.row (x * b.val.val) = VirtualForms.diagonalFunctional D t.rational C a x := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let := D.similitudeSubfieldField t.rational hD
  let := MT
  let := MU
  have hu (m : ℕ) (hm : 0 < m) (hc : m.Coprime p) : IsUnit (m : Γ(Spec (CommRingCat.of κ), ⊤)) :=
    HarrisKottwitzPrimeLocalTuple.awayIndex_isUnit (traitGeometricBase v).obj.hom ⟨m, hm, hc⟩
  let := MI
  obtain ⟨η, ha, hρ, hj⟩ := extend_diagonal t Z hD hreg I Q.frame Q.right
  let τ := Q.twist
  let B := pell η τ
  let : B.IsPerfPair := framedForm_perfect (k := κ) (g := Module.finrank ℚ E * n ^ 2) P
    Z.X.dualWitness compatibility (traitAwayPoint v).hom Z.X.dimension hu hAway Z.X.polarization
    Z.X.isPolarization η τ
  have hb : B.IsAlt := framedForm_alt (k := κ) P Z.X.dualWitness compatibility
    (traitAwayPoint v).hom hAway Z.X.polarization Z.X.isPolarization η τ
  have hl (a : A) (x y : V) : B ((1 ⊗ₜ[ℚ] a) * x) y = B x ((1 ⊗ₜ[ℚ] (starA) a) * y) := by
    have hh := Z.X.rosati ((starA) a)
    rw [(starA).involutive a] at hh
    exact adjoint_frame (k := κ) P Z.X.dualWitness compatibility (traitAwayPoint v).hom hAway
      Z.X.polarization (η := η) (τ := τ) (Z.X.action a) (Z.X.action ((starA) a)) hh (ha a x) (ha _ y)
  have hr (a : S) (x y : V) : B (x * (1 ⊗ₜ[ℚ] (a : A))) y = B x (y * (1 ⊗ₜ[ℚ] (σ) (a : A))) := by
    let b := VirtualChange.conjugation D t.rational hD a
    have hh := Z.adjoint b a (D.involution.involutive a.val)
    change B (x * (1 ⊗ₜ[ℚ] (a : A))) y = B x (y * (1 ⊗ₜ[ℚ] (b : A)))
    exact adjoint_frame (k := κ) P Z.X.dualWitness compatibility (traitAwayPoint v).hom hAway
      Z.X.polarization (η := η) (τ := τ) (Z.ρ a) (Z.ρ b) hh (hρ a x) (hρ b y)
  have hg (x : S) : B (1 ⊗ₜ[ℚ] a) (1 ⊗ₜ[ℚ] (a * x.val)) = algebraMap ℚ Af (Q.row x) := by
    have hu₁ : act (Z.X.action a) (tm I.j (Q.frame 1)) = η (1 ⊗ₜ[ℚ] a) := by
      rw [hj, ha, map_one (j), mul_one]
    have hux : act (Z.X.action a) (tm I.j (Q.frame (1 ⊗ₜ[ℚ] x))) = η (1 ⊗ₜ[ℚ] (a * x.val)) := by
      rw [hj, ha]
      apply congrArg η
      change (1 ⊗ₜ[ℚ] a) * ((1 : Af) ⊗ₜ[ℚ] x.val) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact (congrArg τ (congrArg₂ (fun u v => weil u v) hu₁.symm hux.symm)).trans (Q.pairing x)
  obtain ⟨b, hb'⟩ := VirtualForms.exists_change_of_diagonal D t.rational C hD Af hreg B hb
    (VirtualReference.left_extend B hl) (hr ⟨(a₀).val, Algebra.self_mem_adjoin_singleton _ _⟩)
    a ha₀ Q.row hg
  refine ⟨b, ⟨⟨η, τ, ha, hρ, hb'⟩⟩, fun x => ?_⟩
  apply (algebraMap ℚ Af).injective
  have he := hb' ((1 : Af) ⊗ₜ[ℚ] a) (1 ⊗ₜ[ℚ] (a * x.val))
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc,
    D.harrisHodgePELFormBaseChange_tmul, one_mul, mul_one] at he
  exact (hg _).symm.trans he

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
