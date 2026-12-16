import Langlands.Representation.Classification.RootWeightConeStatement
import Langlands.Analysis.RenardConeProjectionProof
import Mathlib.Data.Finset.BooleanAlgebra

namespace Langlands

universe u v

/-- Silberger's Lemma 7.1 in the root span, by complementing the root index set
in the basis corollary of Renard V.5.5. -/
theorem rootWeightConeDecomposition : RootWeightConeDecompositionStatement.{u, v} := by
  intro ι _ _ E _ _ roots weights hdual _hoffdiag x
  have : FiniteDimensional ℝ E := roots.finiteDimensional_of_finite
  -- Renard indexes the root terms, so the positive weight support is the complement.
  apply compl_bijective.existsUnique_iff.mpr
  simpa only [← Finset.compl_eq_univ_sdiff, compl_compl] using
    (Renard.coneProjectionStatements.{u, v}.2 ι E roots weights hdual x).1

end Langlands
