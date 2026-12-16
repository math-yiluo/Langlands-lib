import Langlands.Shimura.PEL.HarrisKottwitzCrystalIntegralDual
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement

/-! # Recognizing a prime-to-p polarization on the Witt lattice -/

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

/-- A rational polarization whose frame operator identifies the integral dual
with the original Witt lattice lifts to a prime-to-`p` polarization. -/
def CrystalPolarizationLiftStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (P : Prerequisites.{0}) (B : AbelianScheme (Spec (CommRingCat.of k)))
    (Y : DualWitness B) (Δ : VirtualDieudonne p k)
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (μ : Hom0 B (Y.dual P)), Y.IsRationalPolarization P μ →
    (letI := Δ.charP
     letI := Δ.perfect
     let M := Δ.realization.obj (B.pDivisibleGroup p)
     ∀ φ : Module.Dual (FractionRing (WittVector p k)) M.RationalSpace,
       (∀ z : M.X, φ (1 ⊗ₜ[WittVector p k] z) ∈
         (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range) ↔
       ∃ z : M.X, frameOperator (Δ := Δ) i μ φ = 1 ⊗ₜ[WittVector p k] z) →
    ∃ ν : HomP p B (Y.dual P), Y.IsPrimeToPPolarization P p ν ∧ homPToHom0 p _ _ ν = μ

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
