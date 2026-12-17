import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramAtPointReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHolomorphyProof

/-!
# The archimedean segment diagram at a point

Proves Mœglin–Waldspurger (1989), §I.11, Proposition (ii), pp. 641–643, over `ℝ` and `ℂ`
(`SegmentDiagramAtPointStatement`) by applying the reduction `segmentDiagramAtPointReduction`
to the theorems `unitaryHolomorphy`, `restrictedCocycle`, `segmentRealization`,
`segmentImageAtPoint` and `segmentQuotientHolomorphy`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.11 (ii) at the point `s`, for `GL_N(ℝ)` and `GL_N(ℂ)`: under conditions (a), (b),
(c) at `s`, the operators `N(ww', π', λ'(s))` and `N(w, w'π', w'λ'(s))` have the same image,
and `N(σw, w'π', w'λ'(·))` and `N_σ` are holomorphic at `s` for every compact-chart
realization `E`. -/
theorem segmentDiagramAtPoint : SegmentDiagramAtPointStatement :=
  segmentDiagramAtPointReduction unitaryHolomorphy restrictedCocycle segmentRealization
    segmentImageAtPoint segmentQuotientHolomorphy

end Langlands.NormalizedIntertwining.Archimedean
