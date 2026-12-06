import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement
import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction
import Langlands.Automorphic.DivisionHeckeClassCommonLevelProof
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof
import Langlands.Global.CompactQuotientFixedLevelFinitenessProof
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof

namespace Langlands.Automorphic.DivisionHeckeClass

/-- In a Hilbert sum decomposition for the units of a central division algebra, only
finitely many summands belong to the prescribed Hecke class (Deligne–Kazhdan–Vignéras,
B.1.e, Corollary). -/
theorem divisionAlgebraHeckeClassFiniteness : DivisionAlgebraHeckeClassFinitenessStatement :=
  divisionAlgebraHeckeClassFinitenessReduction
    Langlands.Global.divisionAlgebraUnitsCompactQuotient
    divisionHeckeClassCommonLevel
    Langlands.Global.RestrictionSplitCentre.compactQuotientFixedLevelFiniteness
    cuspidalRealizationArchimedeanIsotypic

end Langlands.Automorphic.DivisionHeckeClass
