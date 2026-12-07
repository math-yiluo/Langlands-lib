import Langlands.Correspondence.Laumon.FourierOriginChartComparison
import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeProof

/-! # The vanishing cycles at the origin of the Fourier transform of a perverse complex -/

universe u v w

namespace Langlands.Henniart.Laumon

/-- **The vanishing cycles of the transform at the origin as a finite-chart stalk** (Laumon
(1987), (2.3.2) and Proposition (2.3.2.1) (iii)). For a nontrivial `ψ` there is a system on the
finite chart over the origin (the proof takes `chartConeMaps`) such that, for every functor `K`
with perverse values, there are a functor `V` to lisse sheaves on the punctured trait, a natural map
`q : 𝓕ψ(K)|_{T₀}[-1] ⟶ j₀! V` completing a distinguished specialization triangle at each object,
and natural equivariant linear identifications of the monodromy of `V X` with
`R⁻¹Φ(B_{K X}[1])_{(∞, s̄)}`. -/
theorem fourierOriginVanishingCycles : FourierOriginVanishingCyclesStatement.{u, v, w} :=
  fourierOriginVanishingCyclesReduction curvePerverseOriginGenericCone
    fourierOriginFiniteChartComparison

end Langlands.Henniart.Laumon
