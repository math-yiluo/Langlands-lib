import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphism

/-!
# Reduction of the archimedean unitary isomorphism statement to the cocycle and holomorphy

For `F = ℝ` and `F = ℂ`: the cocycle relation of the normalized operators
(Mœglin–Waldspurger 1989, §I.1 (1)) and their holomorphy at unitary inversion differences
(the first assertion of §I.1 (3)) imply §I.1 (3), holomorphy and bijectivity. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The archimedean cocycle relation MW §I.1 (1) and the holomorphy of MW §I.1 (3) imply
MW §I.1 (3), holomorphy with bijective values, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def UnitaryIsomorphismReductionStatement : Prop :=
  Langlands.NormalizedIntertwining.Archimedean.NormalizedCocycleStatement →
  Langlands.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyStatement →
    Langlands.NormalizedIntertwining.Archimedean.UnitaryIsomorphismStatement

end Langlands.NormalizedIntertwining.Archimedean
