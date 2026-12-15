import Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReductionProof
import Langlands.Representation.NormalizedIntertwining.DiscretePairSimplePoleProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.AdjointProof
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyReductionProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The poles of the normalized transposition of two square-integrable blocks
over a p-adic field, as in Mœglin–Waldspurger, §I.4, Lemma (i). -/
theorem discretePairPoles : DiscretePairPoleStatement.{uF, uV} := by
  have hinv : NormalizedAdjacentInverseStatement.{uF, uV} :=
    normalizedAdjacentInverseReduction (twoBlockGammaCompositionReduction
      (squareIntegrableGammaCompositionLeviReduction
        (Shahidi.leviPinnedLocalCoefficientReduction Shahidi.leviUniformLocalCoefficientGamma
          Shahidi.leviPinnedLocalCoefficientEvaluation)))
  have hT : TemperedHolomorphyStatement.{uF, uV} :=
    temperedHolomorphyReduction normalizedCocycle unnormalizedPresentationExistence_proof
      inversionPairFactorsExistence (adjacentUnitaryHolomorphy_of_adjoint_inverse adjoint hinv)
      temperedStrictHolomorphy
  exact discretePairPoleReduction normalizedCocycle hT
    (langlandsQuotientImage_of_temperedHolomorphy hT) discretePairSimplePole

end Langlands.NormalizedIntertwining
