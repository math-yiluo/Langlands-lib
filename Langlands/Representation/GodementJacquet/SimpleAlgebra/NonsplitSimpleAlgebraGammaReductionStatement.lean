import Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsStatement
import Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataStatement
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInductionZetaDataStatement
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicSubrepresentationStatement

/-! # Reduction of the gamma factors of non-split simple algebras to three premises

The proposition `NonsplitSimpleAlgebraGammaReductionStatement` says that the zeta data of the
absolutely cuspidal representations of non-split simple algebras
(`NonsplitAbsolutelyCuspidalZetaDataStatement`, Godement–Jacquet 1972, §§4–5), the zeta data of
representations induced from maximal parabolic subgroups
(`IdempotentInductionZetaDataStatement`, modelled on Theorem 3.4) and the embedding of irreducible
representations with a nonzero Jacquet module into induced representations
(`IdempotentParabolicSubrepresentationStatement`, Proposition 2.12 with (2.8)) together imply
`NonsplitSimpleAlgebraGammaExistsStatement`. -/

namespace Langlands.GodementJacquet.SimpleAlgebra

/-- The three premises of the Godement–Jacquet reduction to absolutely cuspidal representations
imply the existence of gamma factors for the irreducible admissible representations of the
unit groups of non-split central simple algebras over finite extensions of `ℚ_p`. -/
def NonsplitSimpleAlgebraGammaReductionStatement : Prop :=
  NonsplitAbsolutelyCuspidalZetaDataStatement → IdempotentInductionZetaDataStatement →
    IdempotentParabolicSubrepresentationStatement →
    Langlands.Automorphic.DivisionHeckeClass.NonsplitSimpleAlgebraGammaExistsStatement

end Langlands.GodementJacquet.SimpleAlgebra
