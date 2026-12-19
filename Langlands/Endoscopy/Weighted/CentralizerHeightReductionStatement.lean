import Langlands.Endoscopy.Weighted.CentralizerRealization
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa
import Langlands.GroupScheme.IntegralModel.TorusCentralizerModel
import Langlands.GroupScheme.Rational.SplitTorusRootNegationStatement

/-! # Reduction of the actual centralizer heights to three inputs -/

namespace Langlands.Endoscopy.Weighted

/-- **Reduction of the actual centralizer heights** (Waldspurger §4.3, pp. 142–144). The
existence of actual height data for the centralizer descent (`CentralizerHeightStatement`)
follows from three inputs about reductive groups over local fields: the Iwasawa decomposition
and integrality along a cocharacter of a Levi subgroup with reductive models
(`LeviCocharacterIwasawaStatement`), reductive models of the centralizers of split tori that
contain a maximal torus with a reductive model (`TorusCentralizerModelStatement`), and the
negation stability of the relative roots of split tori (`SplitTorusRootNegationStatement`). -/
def CentralizerHeightReductionStatement.{u, v, w, w'} : Prop :=
  GroupScheme.LeviCocharacterIwasawaStatement.{u} →
    GroupScheme.TorusCentralizerModelStatement.{u} →
    GroupScheme.SplitTorusRootNegationStatement.{u} →
    CentralizerHeightStatement.{u, v, w, w'}

end Langlands.Endoscopy.Weighted
