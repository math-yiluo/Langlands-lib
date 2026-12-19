import Langlands.Endoscopy.Weighted.SimplyConnectedLevi
import Langlands.GroupScheme.IntegralModel.CoverLeviModel
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa

/-! # Reduction of the actual heights on the simply connected Levi cover to two inputs -/

namespace Langlands.Endoscopy.Weighted

/-- **Reduction of the actual heights on the cover** (Waldspurger §4.4, pp. 144 and 147). The
existence of actual height data on the preimage `L_sc` of a Levi subgroup in the simply
connected cover (`CoverHeightStatement`) follows from two inputs about reductive groups over
local fields: reductive models of the preimages `L_sc ⊇ R_sc` whose integral points are the
preimage of the integral points of the ambient model (`CoverLeviModelStatement`), and the
Iwasawa decomposition and integrality along a cocharacter of a Levi subgroup with reductive
models (`LeviCocharacterIwasawaStatement`). -/
def CoverHeightReductionStatement.{u, v, w, w'} : Prop :=
  GroupScheme.CoverLeviModelStatement.{u} →
    GroupScheme.LeviCocharacterIwasawaStatement.{u} →
    CoverHeightStatement.{u, v, w, w'}

end Langlands.Endoscopy.Weighted
