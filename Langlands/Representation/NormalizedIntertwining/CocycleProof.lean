import Langlands.Representation.NormalizedIntertwining.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentInverseReduction
import Langlands.Representation.NormalizedIntertwining.CocycleGammaSquareIntegrableReduction
import Langlands.Representation.NormalizedIntertwining.CocycleGammaLeviReduction
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientReductionProof
import Langlands.Representation.Shahidi.LeviUniformLocalCoefficientGammaProof
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientEvaluationProof

/-! # The cocycle relation of the normalized intertwining operators of p-adic `GL_N` -/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The cocycle relation, from the pinned comparison of Levi-stabilized local coefficients
with pair gamma factors at the universe of the block carriers. -/
theorem normalizedCocycle_of_leviPinned
    (h : Shahidi.LeviPinnedLocalCoefficientGammaStatement.{uF, max uF uV}) :
    NormalizedCocycleStatement.{uF, uV} :=
  normalizedCocycleReduction unnormalizedPresentationExistence_proof
    inversionPairFactorsExistence integralCocycle
    (normalizedAdjacentInverseReduction
      (twoBlockGammaCompositionReduction (squareIntegrableGammaCompositionLeviReduction h)))

/-- The cocycle relation, from the uniform comparison of Levi-stabilized local coefficients
with pair gamma factors and one evaluation with the self-dual measures per pair of ranks. -/
theorem normalizedCocycle_of_leviUniform
    (hU : Shahidi.LeviUniformLocalCoefficientGammaStatement.{uF, max uF uV})
    (hE : Shahidi.LeviPinnedLocalCoefficientEvaluationStatement.{uF, max uF uV}) :
    NormalizedCocycleStatement.{uF, uV} :=
  normalizedCocycle_of_leviPinned (Shahidi.leviPinnedLocalCoefficientReduction hU hE)

/-- The cocycle relation for normalized intertwining operators of p-adic `GL_N`
(Mœglin–Waldspurger, §I.1, property (1)). -/
theorem normalizedCocycle : NormalizedCocycleStatement.{uF, uV} :=
  normalizedCocycle_of_leviUniform Shahidi.leviUniformLocalCoefficientGamma
    Shahidi.leviPinnedLocalCoefficientEvaluation

end Langlands.NormalizedIntertwining
