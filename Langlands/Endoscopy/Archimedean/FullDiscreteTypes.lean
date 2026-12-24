import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.CompactCartan

noncomputable section

open Langlands.RealReductive Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

universe u v w

/-- A single compact representation detects only finitely many irreducible
discrete series up to unitary equivalence, allowing a disconnected group. -/
def FullDiscreteTypesStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.HasCompactCartan →
    ∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ),
    let Q := {π : HilbertRepresentation.{v,w} G | R.IsIrreducibleDiscreteSeries π ∧
      intertwiners π.action R.maximalCompact d τ ≠ ⊥}
    ∃ F ⊆ Q, F.Finite ∧ ∀ π ∈ Q, ∃ π' ∈ F,
      ∃ e : π.Space ≃ₗᵢ[ℂ] π'.Space, ∀ g x, e (π.action g x) = π'.action g (e x)

end Langlands.Endoscopy.Archimedean
