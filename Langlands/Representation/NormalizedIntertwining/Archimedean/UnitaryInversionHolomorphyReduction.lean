import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphy

/-!
# Reduction of archimedean holomorphy at unitary inversion differences to adjacent transpositions

For `F = ℝ` and `F = ℂ`: the cocycle relation of the normalized operators
(Mœglin–Waldspurger 1989, §I.1 (1)), the existence of presentations of the unnormalized
operators, and the first assertion of §I.1 (3) for transpositions of two adjacent blocks imply
the first assertion of §I.1 (3) for every permutation. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The archimedean cocycle relation MW §I.1 (1), the existence of presentations of
`M(σ, π, ·)`, and the holomorphy of MW §I.1 (3) for adjacent transpositions imply the
holomorphy of MW §I.1 (3) for every permutation, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def UnitaryInversionHolomorphyReductionStatement : Prop :=
  Langlands.NormalizedIntertwining.Archimedean.NormalizedCocycleStatement →
  Langlands.NormalizedIntertwining.Archimedean.UnnormalizedPresentationExistence →
  Langlands.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphyStatement →
    Langlands.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyStatement

end Langlands.NormalizedIntertwining.Archimedean
