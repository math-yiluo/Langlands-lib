import Langlands.Representation.Aubert.General.SharpInvolutionReduction
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof
import Langlands.Representation.Aubert.General.RationalTermTransitivityProof
import Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof
import Langlands.Representation.Aubert.General.RationalSharpClassFormulaProof
import Langlands.Representation.Aubert.General.RationalSharpCuspidalSeriesReduction
import Langlands.Representation.Aubert.General.RationalSharpSupportRetentionProof
import Langlands.Representation.Aubert.General.RationalSharpIrreducibleProof

/-! # The double-sharp isomorphism on the actual rational-point families -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert's Corollaire 3.9 (c). For an object in the cuspidal series at `I`,
the two successive terminal cokernels at `I` yield an actual smooth
representation isomorphic to the original object. -/
theorem rationalSharpInvolution : RationalSharpInvolutionStatement.{u, v} :=
  rationalSharpInvolutionStatement_of_inputs.{u, v}
    dynamicInductionFiniteLength.{u, max (u + 1) v}
    dynamicJacquetFiniteLength.{u, max (u + 1) v}
    (rationalInvolutivityStatement_of_inducedK0WeylConjugacy.{u, v}
      rationalInducedK0WeylConjugacy.{u, v})
    rationalSharpClassFormula.{u, v}
    (rationalSharpCuspidalSeries_of_supportRetention_of_irreducible.{u, v}
      rationalSharpSupportRetention.{u, v} rationalSharpIrreducible.{u, v})

end Langlands.Aubert.General.RationalPointFamily
