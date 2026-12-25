import Langlands.Endoscopy.CoTempered.MixedComparisonAssemblyReduction
import Langlands.Endoscopy.CoTempered.MixedComparisonProof
import Langlands.Endoscopy.CoTempered.MixedFactorComparisonProof

/-! # Proof of the mixed comparison assembly of AGIKMS Lemma 4.4.4 -/

namespace Langlands.Endoscopy.CoTempered

universe u v w i g r o a l

/-- AGIKMS Lemma 4.4.4 for the pair `(y, x)`, from its two component statements. -/
theorem mixedComparisonAssembly : MixedComparisonAssemblyStatement.{u,v,w,i,g,r,o,a,l} :=
  MixedComparisonAssembly.of_components mixedComparison mixedFactorComparison

end Langlands.Endoscopy.CoTempered
