import Langlands.Representation.RealReductive.Schwartz

set_option autoImplicit false

open Filter Topology

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

/-- Compact approximation in all mixed seminorms, with convergence at the identity. -/
def SchwartzCompactApproximationAtOneStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), schwartzSpace d f →
    ∃ g : ℕ → R.zeroGroup → ℂ, (∀ n, schwartzSpace d (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ (l r : List R.zeroGroupLieAlgebra) (s : ℝ),
        Tendsto (fun n => schwartzDerivativeSeminorm d l r s (f - g n)) atTop (𝓝 0)) ∧
      Tendsto (fun n => g n 1) atTop (𝓝 (f 1))

end Langlands.RealReductive
