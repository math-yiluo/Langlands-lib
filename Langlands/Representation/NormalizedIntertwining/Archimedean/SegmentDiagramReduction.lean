import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs

/-!
# Reduction of the archimedean segment diagram to its inputs

Mœglin–Waldspurger (1989), §I.11, Proposition, pp. 640–643, for `F = ℝ` and `F = ℂ`
(`SegmentDiagramStatement`) follows from Proposition I.10 (`UnitaryHolomorphyStatement`), the
cocycle relation along a parameter map (`RestrictedCocycleStatement`) and the three inputs of
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs`. See the
paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.11, Proposition, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from MW Proposition I.10,
the cocycle relation §I.1 (1) for restricted families, the realization of `I(J, t)` as the
image of `N(w, w'π', w'λ'(t))`, the factorization of `N(σw, w'π', w'λ'(t))` through that
image, and the image and holomorphy assertions of §I.11 (ii) at the point `s`. -/
def SegmentDiagramReductionStatement : Prop :=
  UnitaryHolomorphyStatement →
  RestrictedCocycleStatement →
  SegmentRealizationStatement →
  SegmentQuotientFactorizationStatement →
  SegmentDiagramAtPointStatement →
  SegmentDiagramStatement

end Langlands.NormalizedIntertwining.Archimedean
