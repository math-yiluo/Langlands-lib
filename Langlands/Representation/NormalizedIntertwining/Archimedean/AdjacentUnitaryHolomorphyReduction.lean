import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-!
# Reduction of archimedean adjacent holomorphy on the unitary axis to the adjoint relation

For `F = ℝ` and `F = ℂ`: the adjoint relation of the normalized operators
(Mœglin–Waldspurger 1989, §I.1 (4)), their cocycle relation (§I.1 (1)) and the existence of
presentations of the unnormalized operators imply the first assertion of §I.1 (3) for the
transposition of two adjacent blocks. This is the argument by which Arthur (1989) deduces
regularity on the imaginary axis for unitary representations from his property (R4). See the
paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The archimedean adjoint relation MW §I.1 (4), the cocycle relation MW §I.1 (1) and the
existence of presentations of `M(σ, π, ·)` imply the holomorphy of MW §I.1 (3) for adjacent
transpositions, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def AdjacentUnitaryHolomorphyReductionStatement : Prop :=
  Langlands.NormalizedIntertwining.Archimedean.AdjointStatement →
  Langlands.NormalizedIntertwining.Archimedean.NormalizedCocycleStatement →
  Langlands.NormalizedIntertwining.Archimedean.UnnormalizedPresentationExistence →
    Langlands.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphyStatement

end Langlands.NormalizedIntertwining.Archimedean
