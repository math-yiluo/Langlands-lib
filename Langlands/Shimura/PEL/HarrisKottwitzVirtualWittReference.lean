import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittDualAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionTorus
import Langlands.Algebra.CentralSimpleRegularComparison
import Langlands.AbelianScheme.PDivisibleGroupDieudonneRank

/-! # The unpolarized rational Dieudonné comparison for an arbitrary virtual reference -/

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

local notation "κ" => LocalResidueClosure v.1
local notation "QW" => FractionRing (WittVector p κ)
open Langlands.CentralSimple VirtualWitt
open private VirtualForms.centralizerEquiv from Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer

local notation "F" => D.similitudeSubfield γ
local notation "g" => ((D.rationalInvolution.underlyingUnit γ) : A)

variable (hD : D.IsDivision)

omit [IsScalarTower ℚ K A] in
private theorem commutes (b : F) (a : A) : Commute (Z.ρ b) (Z.X.action a) :=
  End.ext (((Z.commutant (Z.ρ b)).mp ⟨b, rfl⟩).2 a)

/-- The two actions on the reference joined over the common centre. -/
def jointEnd :
    letI := D.similitudeSubfieldField γ hD
    F ⊗[K] A →ₐ[ℚ] End0 Z.X.abelian := by
  letI := D.similitudeSubfieldField γ hD
  exact jointAction Z.ρ Z.X.action.toRingHom Z.commutes Z.centre

include hD in
private theorem jointEnd_injective :
    letI := D.similitudeSubfieldField γ hD
    Function.Injective (Z.jointEnd hD) := by
  let := D.similitudeSubfieldField γ hD
  let := D.simple
  let := D.central
  let := D.finite
  let : Nontrivial (End0 Z.X.abelian) := Z.faithful.nontrivial
  exact jointAction_injective Z.ρ Z.X.action.toRingHom Z.commutes Z.centre

omit [IsScalarTower E K A] in
include hD in
private theorem centralizer_commutes (hreg : IsRegularRational D γ)
    (H : Type) [Field H] [Algebra ℚ H] (x y : H ⊗[ℚ] A)
    (hx : ∀ b : F, Commute x (1 ⊗ₜ[ℚ] (b : A)))
    (hy : ∀ b : F, Commute y (1 ⊗ₜ[ℚ] (b : A))) : Commute x y := by
  let := D.similitudeSubfieldField γ hD
  let T := Subalgebra.centralizer H {((1 : H) ⊗ₜ[ℚ] g)}
  let e : (H ⊗[ℚ] F) ≃ₐ[H] T :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[H] H)
      (VirtualForms.centralizerEquiv D γ hD hreg)).trans (baseChangeElementCentralizer H g)
  have mem (z : H ⊗[ℚ] A) (hz : ∀ b : F, Commute z (1 ⊗ₜ[ℚ] (b : A))) : z ∈ T := by
    apply (Subalgebra.mem_centralizer_iff H).mpr
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact (hz ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩).symm.eq
  let a : T := ⟨x, mem x hx⟩
  let b : T := ⟨y, mem y hy⟩
  exact congrArg Subtype.val (show a * b = b * a from e.symm.injective
    (by rw [map_mul, map_mul, mul_comm]))

section Bimodule
variable {k N : Type} [Field k] [Field N] [Algebra K N] [Algebra ℚ N]
    (B : AbelianScheme (Spec (CommRingCat.of k))) (d : VirtualDieudonne p k)
    (i : N →ₐ[K] A) (u : A →ₐ[ℚ] End0 B) (w : N →+* End0 B)
local notation "H" => FractionRing (WittVector p k)
local notation "T" => (d.realization.obj (B.pDivisibleGroup p)).RationalSpace
local notation "W" => H ⊗[ℚ] A

/-- The unpolarized two-sided comparison before imposing Frobenius or descent. -/
def HasWittBimodule : Prop :=
  letI := d.charP
  letI := d.perfect
  letI : CharZero H := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  ∃ e : W ≃ₗ[H] Module.Dual H T,
    (∀ (a : A) (x : W) (z : T), e ((1 ⊗ₜ[ℚ] a) * x) z = e x (d.pull p k B B (u a).asHom z)) ∧
    ∀ (b : N) (x : W) (z : T), e (x * (1 ⊗ₜ[ℚ] i b)) z = e x (d.pull p k B B (w b).asHom z)

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional ℚ N] [FiniteDimensional ℚ A] [IsAlgClosed k]

omit [NumberField K] [IsTotallyComplex K] [IsScalarTower ℚ K A] in
private theorem bimodule_of_joint (f : N ⊗[K] A →ₐ[ℚ] End0 B) (hf : Function.Injective f)
    (hf₁ : ∀ a, f ((1 : N) ⊗ₜ[K] a) = u a) (hf₂ : ∀ b, f (b ⊗ₜ[K] (1 : A)) = w b)
    (hc : ∀ (J : Type) [Field J] [Algebra ℚ J] (x y : J ⊗[ℚ] A),
      (∀ b, Commute x (1 ⊗ₜ[ℚ] i b)) → (∀ b, Commute y (1 ⊗ₜ[ℚ] i b)) → Commute x y)
    (n' : ℕ) (hg : B.HasRelativeDimension n') (hA : Module.finrank ℚ A = 2 * n') :
    HasWittBimodule B d i u w := by
  let := d.charP
  let := d.perfect
  let : CharZero H := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  have hd : Module.finrank ℚ A = Module.finrank H (Module.Dual H T) :=
    hA.trans (B.dieudonneDual_finrank p hg d.realization).symm
  let τ := dualAction d B f
  have hi : Function.Injective τ := dualAction_injective d B f hf
  obtain ⟨e, he⟩ := exists_regular_frame i H (hc H) τ hi hd
  refine ⟨e, ?_, ?_⟩
  · intro a x z
    have h := DFunLike.congr_fun (he 1 a x) z
    rw [map_one, ← Algebra.TensorProduct.one_def, mul_one] at h
    unfold τ at h
    rw [dualAction_tmul, one_mul, hf₁] at h
    exact h
  · intro b x z
    have h := DFunLike.congr_fun (he b 1 x) z
    rw [← Algebra.TensorProduct.one_def, one_mul] at h
    unfold τ at h
    rw [dualAction_tmul, one_mul, hf₂] at h
    exact h

end Bimodule
variable (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
include hD in
/-- The reference has the regular bimodule on its dual isocrystal, with
all elements of the generated field acting on the right. -/
theorem exists_witt_reference (hreg : IsRegularRational D γ) :
    letI := D.similitudeSubfieldField γ hD
    HasWittBimodule Z.X.abelian Δ (F).val Z.X.action Z.ρ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let := D.finite
  let := D.simple
  let := D.central
  let := D.similitudeSubfieldField γ hD
  let : Module.Finite ℚ A := Module.Finite.trans (A := K) (M := A)
  let : Module.Finite ℚ (F) := Module.Finite.of_injective (F).val.toRingHom.toRatAlgHom.toLinearMap (fun _ _ h => Subtype.ext h)
  refine bimodule_of_joint Z.X.abelian Δ (F).val Z.X.action Z.ρ (Z.jointEnd hD)
    (Z.jointEnd_injective hD) ?_ ?_ (fun H _ _ => centralizer_commutes hD hreg H)
    (Module.finrank ℚ E * n ^ 2) Z.X.dimension (HarrisTaylor.harris_algebra_finrank D)
  · intro a
    change Z.ρ 1 * Z.X.action a = _
    rw [map_one, one_mul]
  · intro b
    change Z.ρ b * Z.X.action 1 = _
    rw [map_one, mul_one]

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
