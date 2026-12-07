import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramPointInputs

/-!
# Reduction of the archimedean segment diagram at a point to its inputs

Mœglin–Waldspurger (1989), §I.11, Proposition (ii), pp. 641–643, for `F = ℝ` and `F = ℂ`
(`SegmentDiagramAtPointStatement`) follows from Proposition I.10 (`UnitaryHolomorphyStatement`),
the cocycle relation along a parameter map (`RestrictedCocycleStatement`), the realization of
`I(J, t)` (`SegmentRealizationStatement`) and the two statements of
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramPointInputs`. See
the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.11 (ii) at the point `s`, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from MW Proposition
I.10, the cocycle relation §I.1 (1) for restricted families, the realization of `I(J, t)` as the
image of `N(w, w'π', w'λ'(t))`, the inclusion of the image of `N(w, w'π', w'λ'(s))` in the
image of `N(ww', π', λ'(s))`, and the holomorphy at `s` of `N(σw, w'π', w'λ'(·))` and `N_σ`
obtained from that inclusion. -/
def SegmentDiagramAtPointReductionStatement : Prop :=
  UnitaryHolomorphyStatement →
  RestrictedCocycleStatement →
  SegmentRealizationStatement →
  SegmentImageAtPointStatement →
  SegmentQuotientHolomorphyStatement →
  SegmentDiagramAtPointStatement

end Langlands.NormalizedIntertwining.Archimedean
