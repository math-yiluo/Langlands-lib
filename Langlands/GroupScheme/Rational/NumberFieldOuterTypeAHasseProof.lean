import Langlands.Algebra.CentralSimple.MaximalEtaleConjugacyDescent
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Algebra.CentralSimple.NumberFieldLocalGlobalEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryAlmostAllEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingClassProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryLocalRootNeighborhoodProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryRegularLocalProof
import Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceProof
import Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseReduction
import Langlands.GroupScheme.SimplyConnected.OuterTypeAUnitaryAlgebraPresentationProof

/-! # The Hasse kernel for simply connected groups of outer type A -/

universe u

namespace Langlands.GroupScheme

open Langlands.CentralSimple

/-- Every cocycle on a finite Galois field cover of a number field that is locally trivial at
every place is trivial for a simply connected absolutely almost-simple group of outer type `A`. -/
theorem numberFieldOuterTypeAHasse : NumberFieldOuterTypeAHasseStatement.{u} := by
  have hEmbedding : NumberFieldUnitaryEmbeddingStatement.{u} :=
    numberFieldUnitaryEmbeddingReduction numberFieldLandherr numberFieldLocalGlobalEmbedding
      (maximalSubfieldConjugacy_of_etaleOverField maximalEtaleConjugacyOverField)
      numberFieldUnitaryEmbeddingClass
  have hNormTorus : NumberFieldUnitaryNormTorusStatement.{u} :=
    numberFieldUnitaryNormTorusReduction numberFieldUnitaryAlmostAllEmbedding
      numberFieldUnitaryRegularLocal numberFieldUnitaryLocalRootNeighborhood
      Langlands.Global.conjugateReciprocalIrreduciblePlace
  have hNorm : NumberFieldUnitaryNormStatement.{u} :=
    numberFieldUnitaryNormReduction hEmbedding hNormTorus
  exact numberFieldOuterTypeAHasseReduction outerTypeAUnitaryAlgebraPresentation
    numberFieldLandherr hNorm

end Langlands.GroupScheme
