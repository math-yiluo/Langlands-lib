import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesNumeratorTranscriptionProof

/-!
# The signed ρ-cover numerator of a limit of discrete series in split rank at most one

`LimitOfDiscreteSeriesCartanNumeratorRankOneStatement R` is part (a″) of design-note item S14.5
for groups of split rank at most one. The assembly theorem
`limitOfDiscreteSeriesCartanNumeratorRankOne_of_compactCartanCharacter` derives it from the
compact Cartan character formula of limits of discrete series on the identity component of
`⁰G` (`LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R`), and that formula is
`limitOfDiscreteSeriesCompactCartanCharacterRankOne`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The signed ρ-cover numerator of a limit of discrete series, split rank at most one**
(part (a″) of design-note item S14.5 in split rank at most one; Knapp 1986, proof of
Theorem 12.26 (a)). -/
theorem limitOfDiscreteSeriesCartanNumeratorRankOne (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCartanNumeratorRankOneStatement.{u, v, w} R :=
  limitOfDiscreteSeriesCartanNumeratorRankOne_of_compactCartanCharacter R
    (limitOfDiscreteSeriesCompactCartanCharacterRankOne R)

end Langlands.RealReductive
