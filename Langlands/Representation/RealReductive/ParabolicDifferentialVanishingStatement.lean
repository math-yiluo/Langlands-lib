import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ComplexNilradical
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Decay of a parabolic differential system along a split direction -/

set_option autoImplicit false

open Filter Topology UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "Ug" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- A centrally finite family annihilating the nilradical on the left and satisfying
shifted differentiation along a split Levi direction vanishes if it decays at both ends. -/
def ParabolicDifferentialVanishingStatement : Prop :=
  ∀ (I : Ideal R.envelopingCenter), Module.Finite ℂ (R.envelopingCenter ⧸ I) →
    ∀ (L : Ug →ₗ[ℂ] (ℝ → ℂ)), (∀ z ∈ I, ∀ b : Ug, L (z.val * b) = 0) →
    (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
      ∀ b : Ug, L (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * b) = 0) →
    ∀ (H : P.splitPart) (c : ℂ),
    (∀ b t, HasDerivAt (L b) (L (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) * b) t - c * L b t) t) →
    (∀ b, Tendsto (L b) atTop (𝓝 0)) → (∀ b, Tendsto (L b) atBot (𝓝 0)) → L = 0

end Langlands.RealReductive.ParabolicPair
