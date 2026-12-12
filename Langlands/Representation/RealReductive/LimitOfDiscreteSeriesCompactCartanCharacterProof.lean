import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof

/-! # The compact Cartan character of a limit of discrete series -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every regular character function of a limit of discrete series for a connected real
reductive group satisfies the compact Cartan character formula. -/
theorem limitOfDiscreteSeriesCompactCartanCharacter (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCompactCartanCharacterStatement.{u, v, w} R := by
  intro hconnected 𝔱 lam Δ δ hlim μ χ Θ hμ hΘ
  let : ConnectedSpace G := hconnected
  let : μ.IsHaarMeasure := hμ
  exact hlim.compactCartanCharacter hΘ

end Langlands.RealReductive
