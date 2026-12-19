import Langlands.Endoscopy.Weighted.CentralizerHeightReduction
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaProof
import Langlands.GroupScheme.IntegralModel.TorusCentralizerModelProof
import Langlands.GroupScheme.Rational.SplitTorusRootNegationProof

/-! # Actual heights on `G̃` and on the connected centralizer (Waldspurger 2009, §4.3) -/

namespace Langlands.Endoscopy.Weighted

universe u v w w'

/-- **Actual centralizer heights.** For twisted hyperspecial Levi data on `G`, a point with
connected centralizer `D`, a model of `D` in good position, a Levi subgroup of `D` and compatible
Levi tori, there are actual height data for the descent of weights (Waldspurger 2009, §4.3,
pp. 142–144). The reduction `centralizerHeightReduction` applied to the Iwasawa decomposition
along Levi cocharacters, the reductive models of torus centralizers and the negation stability
of relative roots of split tori. -/
theorem centralizerHeight : CentralizerHeightStatement.{u, v, w, w'} :=
  centralizerHeightReduction GroupScheme.IntegralModel.leviCocharacterIwasawa
    GroupScheme.IntegralModel.torusCentralizerModel GroupScheme.splitTorusRootNegation

end Langlands.Endoscopy.Weighted
