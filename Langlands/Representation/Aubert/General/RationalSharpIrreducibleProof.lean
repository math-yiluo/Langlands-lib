import Langlands.Representation.Aubert.General.SharpIrreducibleReduction
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof
import Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof
import Langlands.Representation.Aubert.General.RationalInductionK0Assembly
import Langlands.Representation.Aubert.General.RationalTermTransitivityProof
import Langlands.Representation.Aubert.General.RationalGeometricK0Expansion
import Langlands.Representation.Aubert.General.RationalSharpClassFormulaInputs
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryExactnessDetection
import Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof

/-! # Irreducibility of the actual Aubert terminal cokernel -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert's Corollaire 3.9 (b) on the actual rational-point families.
The terminal cokernel of an object in the cuspidal series is irreducible,
including nonzero. -/
theorem rationalSharpIrreducible : RationalSharpIrreducibleStatement.{u, v} := by
  have hCompat : RationalInductionCompatibilityStatement.{u, v} :=
    rationalInductionCompatibility_of_expansion_and_inducedWeyl
      ⟨rationalGeometricK0Expansion, rationalInducedK0WeylConjugacy⟩
  exact rationalSharpIrreducibleStatement_of_inputs.{u, v}
    dynamicInductionFiniteLength.{u, max (u + 1) v}
    dynamicJacquetFiniteLength.{u, max (u + 1) v}
    hCompat
    (rationalInvolutivityStatement_of_inductionCompatibility hCompat)
    (rationalSharpClassFormulaReduction
      rationalCorrectedGradedVanishing
      rationalSupportCategoryInductionJacquet
      rationalSupportCategoryExactnessDetection
      rationalSupportCategoryJacquetVanishing)

end Langlands.Aubert.General.RationalPointFamily
