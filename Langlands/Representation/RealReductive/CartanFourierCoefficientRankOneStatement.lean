import Langlands.Representation.RealReductive.CartanFourierCoefficientStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Fourier coefficients of Cartan invariant integrals in split rank at most one

The split-rank restriction of `CartanFourierCoefficientStatement` retains the Schwartz
pairing and the Fourier coefficient formula with its inducing data.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Integrability of Schwartz pairings and the Cartan Fourier coefficient formula for
groups whose θ-stable Cartans have split rank at most one modulo the central split Lie
algebra. -/
def CartanFourierCoefficientRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → CartanFourierCoefficientStatement.{u, v, w} R

end Langlands.RealReductive
