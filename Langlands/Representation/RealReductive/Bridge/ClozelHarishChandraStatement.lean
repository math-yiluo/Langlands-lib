import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false

def ClozelHarishChandraStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)),
    (∀ k ∈ R.maximalCompact, σ.inverseUnits k ∈ R.maximalCompact) →
  ∀ V : HilbertRepresentation.{0,0} (ComplexGroup n),
    (FiniteDimensional ℂ V.Space ∨ (V.IsIrreducible ∧ V.IsUnitary)) →
    IsAdmissibleLC V.action R.maximalCompact ∧
    (∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ d),
        V.IsIrreducible → (GKModule.ofRepresentation V.toFrechet ρ d h).HasFiniteLength) ∧
    ∀ I : V.Space →L[ℂ] V.Space,
      (∀ g, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
      ∃ IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet,
        ∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)

end Langlands.RealReductive.Bridge
