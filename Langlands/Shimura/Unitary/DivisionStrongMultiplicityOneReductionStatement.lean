import Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneStatement
import Langlands.Shimura.Unitary.DivisionGlobalJacquetLanglandsStatement
import Langlands.Shimura.Unitary.GeneralLinearDiscreteStrongMultiplicityOneStatement

/-! # Strong multiplicity one for a division algebra from global Jacquet–Langlands

The implication of Badulescu 2008, §5.1, proof of Theorem 5.1(c) for `n = 1`: strong
multiplicity one for the discrete spectrum of `GL_{r+1}` and the global Jacquet–Langlands transfer
of Theorem 5.1(a) give strong multiplicity one for the unit group of a central division algebra
over a totally complex number field. The module states the implication and contains no proof. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Strong multiplicity one for a division algebra from global Jacquet–Langlands**
(Badulescu 2008, proof of Theorem 5.1(c), case `n = 1`). Strong multiplicity one for the
discrete spectrum of `GL_{r+1}` (`GeneralLinearDiscreteStrongMultiplicityOneStatement`) and the
global Jacquet–Langlands transfer (`DivisionGlobalJacquetLanglandsStatement`) imply strong
multiplicity one for the unit group of a central division algebra
(`DivisionStrongMultiplicityOneStatement`). -/
def DivisionStrongMultiplicityOneReductionStatement : Prop :=
  GeneralLinearDiscreteStrongMultiplicityOneStatement →
    DivisionGlobalJacquetLanglandsStatement →
      DivisionStrongMultiplicityOneStatement

end Langlands.Shimura.HarrisClozel
