import Langlands.Algebra.CentralSimple.MaximalEtaleConjugacyDescent
import Langlands.Algebra.CentralSimple.NumberFieldLocalGlobalEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryAlmostAllEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingClassProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryLocalRootNeighborhoodProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryRegularLocalProof
import Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceProof
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingProof
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianTypeD4Isotropy
import Langlands.GroupScheme.Rational.NumberFieldTypeE6TotallyComplexAssembly
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarianProof
import Langlands.GroupScheme.Rational.TrialitarianQuadraticQuasiSplitProof

/-! # Cohomology vanishing for E₆ over totally complex number fields -/

universe u

namespace Langlands.GroupScheme

open Langlands.CentralSimple

/-- Every cocycle on a finite Galois field cover of a totally complex number field is trivial
for a simply connected absolutely almost-simple group of type E₆. -/
theorem numberFieldTotallyComplexTypeE6Vanishing :
    NumberFieldTotallyComplexTypeE6VanishingStatement.{u} := by
  have hEmbedding : NumberFieldUnitaryEmbeddingStatement.{u} :=
    numberFieldUnitaryEmbeddingReduction numberFieldLandherr numberFieldLocalGlobalEmbedding
      (maximalSubfieldConjugacy_of_etaleOverField maximalEtaleConjugacyOverField)
      numberFieldUnitaryEmbeddingClass
  have hNormTorus : NumberFieldUnitaryNormTorusStatement.{u} :=
    numberFieldUnitaryNormTorusReduction numberFieldUnitaryAlmostAllEmbedding
      numberFieldUnitaryRegularLocal numberFieldUnitaryLocalRootNeighborhood
      Langlands.Global.conjugateReciprocalIrreduciblePlace
  have hNorm := numberFieldUnitaryNormReduction hEmbedding hNormTorus
  have hOuter := numberFieldOuterTypeAHasse_of_unitaryPresentation outerTypeAUnitaryAlgebraPresentation
    numberFieldLandherr hNorm
  have hTrial := numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit
    (numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
      totallyComplexQuasiSplitTrialitarianCocycleVanishing)
  have hInner := numberFieldTotallyComplexInnerTypeE6IsotropyReduction hTrial
    numberFieldTorusCocycleCyclotomicSplitting hOuter
  exact numberFieldTotallyComplexTypeE6Vanishing_of_innerIsotropy hInner hOuter

end Langlands.GroupScheme
