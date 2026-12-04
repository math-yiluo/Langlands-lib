import Langlands.BushnellKutzko.GLMaximalSimpleTypeLabelBoundProof
import Langlands.BushnellKutzko.SupercuspidalClassConjugateTypeTwistProof
import Langlands.BushnellKutzko.SupercuspidalClassMaximalTypeProof
import Langlands.BushnellKutzko.SupercuspidalClassTypeInvariantsProof
import Langlands.Correspondence.HenniartGLUpperBoundReductionProof

/-! # The supercuspidal stratum upper bound -/

namespace Langlands.Henniart

open Langlands.BushnellKutzko

universe uK uV

/-- The supercuspidal stratum upper bound, obtained from the reduction with the
maximal simple type existence, the torsion number and Swan exponent formulas, the
unramified twist comparison and the label bound, all at type carrier universe `0`. -/
theorem supercuspidalStratumUpperBound :
    SupercuspidalStratumUpperBoundStatement.{uK, uV} :=
  UpperBoundReduction.supercuspidalStratumUpperBoundReduction.{uK, uV, 0}
    supercuspidalClassMaximalType.{uK, uV, 0}
    supercuspidalClassTypeInvariants.{uK, uV, 0}
    supercuspidalClassConjugateTypeTwist.{uK, uV, 0}
    glMaximalSimpleTypeLabelBound.{uK, 0}

end Langlands.Henniart
