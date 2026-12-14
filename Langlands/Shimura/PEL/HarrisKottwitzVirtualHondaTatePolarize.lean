import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement
import Langlands.Shimura.Unitary.Involution

/-! # Averaging rational polarizations on an abelian variety -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Make the given division algebra action adjoint for its positive
involution, preserving old adjoint pairs commuting with the action. -/
def VirtualPolarizeStatement {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] (σ : AlgebraInvolution ℚ A) (τ : A →ₗ[ℚ] ℚ)
    (P : Prerequisites.{0}) {k : Type} [Field k] [IsAlgClosed k]
    (X : AbelianScheme (Spec (CommRingCat.of k))) (W : DualWitness X)
    (ρ : A →ₐ[ℚ] End0 X) (μ : Hom0 X (W.dual P)) : Prop :=
  (∀ x : A, x ≠ 0 → IsUnit x) → (∀ x, x ≠ 0 → 0 < τ (x * σ x)) →
  W.IsRationalPolarization P μ →
  let adj := fun (ν : Hom0 X (W.dual P)) (f g : End0 X) =>
    comp0 _ _ _ f.asHom ν = comp0 _ _ _ ν (W.rationalMap P W g.asHom)
  ∃ ν : Hom0 X (W.dual P), W.IsRationalPolarization P ν ∧
    (∀ a, adj ν (ρ a) (ρ (σ a))) ∧
    ∀ f g, adj μ f g → (∀ a, Commute f (ρ a)) → (∀ a, Commute g (ρ a)) → adj ν f g

end Langlands.Shimura.PEL.KottwitzPointCount
