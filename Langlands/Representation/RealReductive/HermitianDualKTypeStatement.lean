import Langlands.Representation.RealReductive.IndexDensity
import Langlands.Representation.Archimedean.HermitianExtremalInvariantsStatement

/-! # The contragredient compact type of a Hermitian grading -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a finite dimensional irreducible module of a Hermitian pair, the
negative invariants of the contragredient form a differentiable compact
type. Its inverse trace is the trace on the positive invariants. -/
def HermitianDualKTypeStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (H : HermitianGrading R.harishChandraPair)
    (V : Type w) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (κ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V),
    R.harishChandraPair.IsGKModule κ π → IsIrreducibleLieRepresentation π →
    let E := H.minusInvariants (dualLieRepresentation π)
    let A := H.plusInvariants π
    ∃ (σK : Representation ℂ R.maximalCompact E)
      (σ : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
      (ηK : Representation ℂ R.maximalCompact A),
      R.IsKTypeDifferential σK σ ∧
      (∀ k (f : E), (σK k f).val = (κ.dual k) f.val) ∧
      (∀ (X : R.harishChandraPair.kAlgebra) (f : E),
        (σ X f).val = dualLieRepresentation π (X : R.complexLieAlgebra) f.val) ∧
      (∀ k (a : A), (ηK k a).val = κ k a.val) ∧
      (∀ k X f, σK k (σ X f) = σ (R.harishChandraPair.kAdLieHom k X) (σK k f)) ∧
      ∀ k, LinearMap.trace ℂ E (σK k⁻¹) = LinearMap.trace ℂ A (ηK k)

end Langlands.RealReductive
