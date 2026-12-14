import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormConjugator
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonOperators

/-! # Recovering the right field action in a virtual frame -/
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
namespace VirtualWitt

section Abstract
variable {J L V S : Type} [Field J] [Field L] [Algebra J L] [Ring V] [Algebra J V]
    [AddCommGroup S] [Module L S] (w : Vˣ) (η : V →ₗ[J] Module.Dual L S)

/-- Return from the twisted coordinates to coordinates where the rational
entry acts on the right. -/
def returned : V →ₗ[J] Module.Dual L S := η.comp ((w⁻¹).mulRightLinearEquiv J).toLinearMap

theorem returned_apply (x : V) : returned w η x = η (x * w.inv) := rfl

theorem returned_period (φ : V → V) (π : S →ₗ[L] S) (g : Vˣ)
    (hp : ∀ x, φ x * w.val * g.val = x * w.val) (hd : ∀ x z, η (φ x) (π z) = η x z)
    (x : V) (z : S) : returned w η (x * g.val) z = returned w η x (π z) := by
  have hy : φ (x * g.val * w.inv) = x * w.inv := by
    have he := hp (x * g.val * w.inv)
    rw [mul_assoc (x * g.val), w.inv_val, mul_one] at he
    apply w.isUnit.mul_right_cancel
    apply g.isUnit.mul_right_cancel
    rw [he, mul_assoc x, w.inv_val, mul_one]
  rw [returned_apply, returned_apply, ← hd, hy]

end Abstract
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

variable [Module.Finite ℚ A] (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier) (hD : D.IsDivision)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
    {k : Type} [Field k] [IsAlgClosed k] {B : AbelianScheme (Spec (CommRingCat.of k))}
    (Δ : VirtualDieudonne p k) (action : A →ₐ[ℚ] End0 B) (π : End0 B)
    (ρ : D.similitudeSubfield t.rational →+* End0 B)

local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "g" => (D.rationalInvolution.underlyingUnit t.rational).val
local notation "F" => D.similitudeSubfield t.rational
local notation "w" => t.normConjugator U hm

omit [NumberField K] [IsTotallyComplex K] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem scalar_commute (a : K) (x : V) :
    x * (1 ⊗ₜ[ℚ] algebraMap K A a) = (1 ⊗ₜ[ℚ] algebraMap K A a) * x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | tmul b x => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Algebra.commutes]

include hD in
/-- The generator and the common centre determine the entire right action. -/
theorem returned_right
    (hc : ∀ a : K, ρ (algebraMap K (F) a) = action (algebraMap K A a))
    (hg : ρ ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩ = π) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := (unramified U k).embedding.toAlgebra
    let T := operators U t.delta Δ action π
    ∀ η : T.space, ∀ b : F, ∀ x z, returned (w) η.val (x * (1 ⊗ₜ[ℚ] (b : A))) z =
      returned (w) η.val x (Δ.pull p k B B (ρ b).asHom z) := by
  let := Δ.charP
  let := Δ.perfect
  let := (unramified U k).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  let T := operators U t.delta Δ action π
  let P := VirtualDatum.pullAction Δ ρ
  intro _ η b
  let α := returned (w) η.val
  obtain ⟨b, hb⟩ := b
  change b ∈ Algebra.adjoin K ({g} : Set A) at hb
  change ∀ x z, α (x * (1 ⊗ₜ[ℚ] b)) z = α x (P ⟨b, hb⟩ z)
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    change ∀ x z, α (x * (1 ⊗ₜ[ℚ] g)) z =
      α x (Δ.pull p k B B (ρ ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩).asHom z)
    rw [hg]
    exact returned_period (w) η.val (T.Φ^[r]) T.π
      (D.rationalInvolution.diagonalPoints J t.rational).val.1
      (t.normConjugator_period U hm) η.property.2
  | algebraMap a =>
    intro x z
    change α (x * (1 ⊗ₜ[ℚ] algebraMap K A a)) z = α x (Δ.pull p k B B (ρ (algebraMap K (F) a)).asHom z)
    rw [hc, scalar_commute]
    unfold α
    rw [returned_apply, returned_apply, mul_assoc]
    exact η.property.1 _ _ _
  | add y z hy hz h'y h'z =>
    intro x s
    change α (x * (1 ⊗ₜ[ℚ] (y + z))) s = α x (P ((⟨y, hy⟩ : F) + ⟨z, hz⟩) s)
    rw [TensorProduct.tmul_add, mul_add, map_add, LinearMap.add_apply, h'y, h'z, map_add,
      LinearMap.add_apply, map_add]
  | mul y z hy hz h'y h'z =>
    intro x s
    change α (x * (1 ⊗ₜ[ℚ] (y * z))) s = α x (P ((⟨y, hy⟩ : F) * ⟨z, hz⟩) s)
    rw [show (1 : J) ⊗ₜ[ℚ] (y * z) = (1 ⊗ₜ[ℚ] y) * (1 ⊗ₜ[ℚ] z) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], ← mul_assoc, h'z, h'y, map_mul]
    rfl

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
