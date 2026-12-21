import Langlands.Stabilization.Spectral.AdelicCharacter

/-! # Independence of twisted adelic characters -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

universe u v w

/-- For irreducible adelic representations with pairwise inequivalent ordinary
test modules, the twisted traces on compact-finite adelic tests are linearly
independent. The twists are allowed to vary with the representations. -/
def AdelicCharacterIndependenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : AdelicTwist F G) (I : Type w) (π : I → AdelicOmegaRep.{u,v} D),
    (∀ i, (π i).IsIrreducible) →
    Pairwise (fun i j => ¬ Nonempty ((π i).core ≃ₗ[D.TestAlgebra] (π j).core)) →
    LinearIndependent ℂ (fun i => (π i).character)

end Langlands.Stabilization.Spectral
