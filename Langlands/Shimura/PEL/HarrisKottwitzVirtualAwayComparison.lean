import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayPolarized
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayHodge
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportTate
import Langlands.AbelianScheme.Tate.AwayTwistBasis

/-! # Comparison of the two away forms on an arbitrary virtual reference -/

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
private theorem adjoint_frame {k Ω : Type} [Field k] [Field Ω]
    {X : AbelianScheme (Spec (CommRingCat.of k))}
    (P : Prerequisites.{0}) (W : DualWitness X) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k))
    {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (lam : Hom0 X (W.dual P))
    {V : Type} [AddCommGroup V] [Module (PrimeToFiniteAdeles p) V]
    (η : letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp (Over.mk s) hAway
         V ≃ₗ[PrimeToFiniteAdeles p] Tate.RationalAwayAt X s p)
    (τ : letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk s).left, ⊤) hAway
         TateTwist.Divisibility.RationalAway Γ((Over.mk s).left, ⊤) p ≃ₗ[PrimeToFiniteAdeles p] PrimeToFiniteAdeles p)
    (a b : End0 X)
    (hab : comp0 _ _ _ b.asHom lam = comp0 _ _ _ lam (W.rationalMap P W a.asHom))
    {x y x' y' : V} (hx : VirtualAway.endAction (Over.mk s) hAway X a (η x) = η x')
    (hy : VirtualAway.endAction (Over.mk s) hAway X b (η y) = η y') :
    VirtualAway.framedForm P W compatibility s hAway lam η τ x' y =
      VirtualAway.framedForm P W compatibility s hAway lam η τ x y' := by
  rw [VirtualAway.framedForm_apply, VirtualAway.framedForm_apply, ← hx, ← hy]
  exact congrArg τ (VirtualAway.adjoint_form (Over.mk s) hAway P W compatibility lam a b hab (η x) (η y))

set_option synthInstance.maxHeartbeats 300000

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
    (hD : D.IsDivision) (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents)

local notation "w" => t.awayConjugator hreg hm
local notation "act" => endAction pt hAway Z.X.abelian
local notation "pell" => framedForm P Z.X.dualWitness compatibility (traitAwayPoint v).hom
  hAway Z.X.polarization
local notation "MT" => GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
local notation "MU" => TateTwist.Divisibility.primeToFiniteAdeleModule tw hAway

/-- The two frames and the conjugation-fixed adelic unit that converts the
reference form to the prescribed away Hodge form. -/
structure AwayComparison where
  frame : letI := MT; V ≃ₗ[Af] Tate.RationalAway Z.X.abelian pt p
  twist : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af
  left : ∀ a x, act (Z.X.action a) (frame x) = frame ((1 ⊗ₜ[ℚ] a) * x)
  right : ∀ a : S, ∀ x, act (Z.ρ a) (frame x) = frame (x * (1 ⊗ₜ[ℚ] (a : A)))
  unit : letI := D.similitudeSubfieldField t.rational hD; (Af ⊗[ℚ] S)ˣ
  fixed : letI := D.similitudeSubfieldField t.rational hD
          Algebra.TensorProduct.map (AlgHom.id Af Af) (VirtualChange.conjugation D t.rational hD) unit.val = unit.val
  pairing : letI := D.similitudeSubfieldField t.rational hD
            ∀ x y, pell frame twist (x * (w).val)
              (y * (w).val * VirtualForms.inclusion D t.rational Af unit.val) =
              D.harrisHodgePELFormBaseChange C Af x y

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] [Fact p.Prime] in
private theorem left_extend (B : LinearMap.BilinForm Af V)
    (hl : ∀ (a : A) (x y : V), B ((1 ⊗ₜ[ℚ] a) * x) y = B x ((1 ⊗ₜ[ℚ] (starA) a) * y))
    (z x y : V) : B (z * x) y = B x ((D.harrisHodgePELAlgebra C).rationalInvolution.baseChange Af z * y) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, add_mul, LinearMap.add_apply, ha, hb]
  | tmul r a =>
    rw [AlgebraInvolution.baseChange_tmul]
    change B ((r ⊗ₜ[ℚ] a) * x) y = B x ((r ⊗ₜ[ℚ] (starA) a) * y)
    have he (b : A) : r ⊗ₜ[ℚ] b = r • ((1 : Af) ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, he ((starA) a), smul_mul_assoc, smul_mul_assoc, map_smul, LinearMap.smul_apply, map_smul, hl]

theorem nonempty_awayComparison : Nonempty (AwayComparison t Z compatibility hD hreg hm) := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let := D.similitudeSubfieldField t.rational hD
  let := MT
  let := MU
  have hu (m : ℕ) (hm : 0 < m) (hc : m.Coprime p) : IsUnit (m : Γ(Spec (CommRingCat.of κ), ⊤)) :=
    HarrisKottwitzPrimeLocalTuple.awayIndex_isUnit (traitGeometricBase v).obj.hom ⟨m, hm, hc⟩
  have hq (q : TateTwist.Divisibility.AwayPrime p) : (q.val.val : κ) ≠ 0 := by
    have hunit := (hu _ q.val.property.pos q.property).map (Scheme.ΓSpecIso (CommRingCat.of κ)).hom.hom
    simpa only [map_natCast] using hunit.ne_zero
  obtain ⟨η, ha, hρ⟩ := Z.tate
  let τ : TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af :=
    (TateTwist.Divisibility.awayAdeleBasisOf hAway
      (TateTwist.Divisibility.geometricAwayIntegralBasis κ hq)).symm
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
  obtain ⟨d, hd, he⟩ := t.exists_awayHodge_change C hreg hm hD B hb (left_extend B hl) hr
  exact ⟨⟨η, τ, ha, hρ, d, hd, he⟩⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
