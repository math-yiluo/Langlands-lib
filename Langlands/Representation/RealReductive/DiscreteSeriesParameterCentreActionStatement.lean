import Langlands.Representation.RealReductive.CompactCartanExponentialStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # The central action of a discrete series with a regular parameter -/

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The shifted Cartan character of a regular parameter determines the action
of the centre lying in that Cartan. -/
def DiscreteSeriesParameterCentreActionStatement (R : RealReductiveGroup A G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.zeroGroup = ⊤ → R.IsInnerType → CompactCartanExponentialStatement R →
    ∀ {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
      (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
      {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v, w} G} {lam : 𝔱 →ₗ[ℝ] ℂ},
      R.IsDiscreteSeriesOfParameter 𝔱 lam μ π →
        ∃ ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ, Continuous ξ ∧
          R.IsCharacterDifferential 𝔱 ξ
            (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)) ∧
          ∀ (z : Subgroup.center G) (x : π.Space),
            π.action (z : G) x = (ξ ⟨z, hZ z.property⟩ : ℂ) • x

end Langlands.RealReductive
