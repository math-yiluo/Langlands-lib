import Langlands.Shimura.PEL.HarrisKottwitzMarkingWeil

/-! # Pulling the dual isocrystal pairing back along rational morphisms -/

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
open Langlands.GroupScheme Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open Opposite
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "G" => B.pDivisibleGroup p
local notation "M" => Δ.realization.obj G

variable {X : AbelianScheme (Spec (CommRingCat.of k))} {Z : DualWitness X}
local notation "QW" => FractionRing (WittVector p k)

variable (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (j : (Z.dual P).pDivisibleGroup p ≅ (X.pDivisibleGroup p).dual Δ.exactness)

/-- The form on the linear dual of the rational Dieudonné module. -/
def framePairing (lam : Hom0 B (Y.dual P)) :=
  letI := Δ.charP
  letI := Δ.perfect
  fun φ ψ : Module.Dual QW (M).RationalSpace => φ (frameOperator (Δ := Δ) i lam ψ)

theorem framePairing_pullback (hi : IsWeilDual (P := P) B Y Δ i)
    (hj : IsWeilDual (P := P) X Z Δ j) (f : Hom0 B X) (lam : Hom0 X (Z.dual P)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ ψ : Module.Dual QW (M).RationalSpace,
      framePairing (Δ := Δ) i (Y.rationalPullback P Z f lam) φ ψ =
        framePairing (Δ := Δ) j lam (φ.comp (Δ.pull p k B X f)) (ψ.comp (Δ.pull p k B X f)) := by
  let := Δ.charP
  let := Δ.perfect
  intro φ ψ
  unfold framePairing
  rw [frameOperator_pullback i j hi hj]
  rfl

theorem framePairing_smul (lam : Hom0 B (Y.dual P)) (q : ℚ) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ ψ : Module.Dual QW (M).RationalSpace,
      framePairing (Δ := Δ) i (q • lam) φ ψ =
        (q : QW) * framePairing (Δ := Δ) i lam φ ψ := by
  let := Δ.charP
  let := Δ.perfect
  intro φ ψ
  unfold framePairing frameOperator
  rw [Δ.pull_smul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    map_smul, smul_eq_mul]

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
