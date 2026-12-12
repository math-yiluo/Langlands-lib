import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesNumeratorTranscriptionProof

/-!
# The signed ρ-cover numerator of a limit of discrete series

`LimitOfDiscreteSeriesCartanNumeratorStatement R` is part (a″) of design-note item S14.5. The
assembly theorem `limitOfDiscreteSeriesCartanNumerator_of_compactCartanCharacter` derives it from
the compact Cartan character formula of limits of discrete series,
`LimitOfDiscreteSeriesCompactCartanCharacterStatement`, for the identity component of `⁰G`.
That formula holds for every real reductive group whose underlying topological group is
connected, with no hypothesis on the split rank: it is
`RealReductiveGroup.IsLimitOfDiscreteSeries.compactCartanCharacter`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The signed ρ-cover numerator of a limit of discrete series** (part (a″) of design-note
item S14.5; Knapp 1986, proof of Theorem 12.26 (a)): for every limit of discrete series of
compact Cartan data on `⁰G`, the regular character on the ρ-cover of an elliptic Cartan
subgroup of `G` has the signed alternating numerator. -/
theorem limitOfDiscreteSeriesCartanNumerator (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCartanNumeratorStatement.{u, v, w} R :=
  limitOfDiscreteSeriesCartanNumerator_of_compactCartanCharacter R fun _ => by
    intro hconnected _ _ _ _ hlim _ _ _ hμ hΘ
    have := hconnected
    have := hμ
    exact hlim.compactCartanCharacter hΘ

end Langlands.RealReductive
