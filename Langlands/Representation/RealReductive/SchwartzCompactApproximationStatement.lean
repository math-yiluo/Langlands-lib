import Langlands.Representation.RealReductive.Schwartz
import Langlands.Representation.RealReductive.InnerType

/-! # Compact approximation for the mixed Schwartz seminorms -/

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

/-- Sequential form of the density of smooth functions of compact support, in the
mixed derivative seminorms of the Harish-Chandra Schwartz space on `⁰G`. Compare
Harish-Chandra, *Discrete series II* (1966), Theorem 2, p. 20 and §13, pp. 26–27. -/
def SchwartzCompactApproximationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
      ∃ g : ℕ → R.zeroGroup → ℂ, (∀ n, R.schwartzSpace d (g n) ∧ HasCompactSupport (g n)) ∧
        ∀ (left right : List R.zeroGroupLieAlgebra) (s : ℝ),
          Tendsto (fun n => schwartzDerivativeSeminorm d left right s (f - g n))
            atTop (𝓝 0)

end Langlands.RealReductive
