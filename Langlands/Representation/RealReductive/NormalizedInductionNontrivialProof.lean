import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.InductionNontrivial

/-! # Proof of `NormalizedInductionNontrivialStatement` -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Induced representations of nonzero representations are nonzero**: the proof of
`NormalizedInductionNontrivialStatement R` for every linear real reductive group `R`. The
hypothesis that `R` has connected real points is not used. -/
theorem normalizedInductionNontrivial (R : RealReductiveGroup 𝔸 G) :
    NormalizedInductionNontrivialStatement.{u, v, w} R :=
  fun _ P σ ν _ => P.nontrivial_normalizedInduction σ ν

end Langlands.RealReductive
