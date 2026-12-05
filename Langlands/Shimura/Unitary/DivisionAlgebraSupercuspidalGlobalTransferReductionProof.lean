import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferReductionStatement
import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReductionProof
import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationProof
import Langlands.Automorphic.DivisionHeckeClassPlaceLevelReduction
import Langlands.Automorphic.DivisionHeckeClassCommonLevelReduction
import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof
import Langlands.Global.CompactQuotientFixedLevelFinitenessProof
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.Global.Arithmetic.HarrisFiniteCharacterCorrectionProof

/-! # Transfer from `GL_{r+1}` to a central division algebra: proof of the reduction

`divisionAlgebraHeckeClassFiniteness_of_placeLevel` derives the finiteness of Hecke classes on
the division side from `DivisionOutsideComponentsPlaceLevelStatement`, and
`divisionAlgebraSupercuspidalGlobalTransferReduction` proves
`DivisionAlgebraSupercuspidalGlobalTransferReductionStatement` from
`divisionAlgebraSupercuspidalGlobalTransfer_of_remaining`. See the paired Markdown. -/

noncomputable section

namespace Langlands.Shimura.HarrisClozel

open Langlands.Automorphic Langlands.Automorphic.DivisionHeckeClass Langlands.Global

/-- The finiteness of Hecke classes on the division side, from the place-level bound and the
proved Library inputs. -/
theorem divisionAlgebraHeckeClassFiniteness_of_placeLevel
    (hL : DivisionOutsideComponentsPlaceLevelStatement) :
    DivisionAlgebraHeckeClassFinitenessStatement :=
  divisionAlgebraHeckeClassFinitenessReduction divisionAlgebraUnitsCompactQuotient
    (divisionHeckeClassCommonLevelReduction (divisionHeckeClassPlaceLevelReduction hL))
    RestrictionSplitCentre.compactQuotientFixedLevelFiniteness
    cuspidalRealizationArchimedeanIsotypic

/-- **Transfer from `GL_{r+1}` to a central division algebra.** The place-level bound and the
local correspondence imply `DivisionAlgebraSupercuspidalGlobalTransferStatement`. -/
theorem divisionAlgebraSupercuspidalGlobalTransferReduction :
    DivisionAlgebraSupercuspidalGlobalTransferReductionStatement := by
  intro hL hJL F A _ _ _ _ _ r hcen hunit hAn v w hdat hCST hD S P χ hχ hSχ b hb hsrc
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  have := hcen
  obtain ⟨hvw, hv, hw, hsplit, hsInf⟩ := hdat
  obtain ⟨hS, hirr, hsc, hsq⟩ := hsrc
  have hU : S.realization.IsUnitarizable :=
    S.isUnitarizable_of_hasUnitaryCentralCharacter ⟨χ, hχ, hSχ⟩
  exact divisionAlgebraSupercuspidalGlobalTransfer_of_remaining
    Langlands.TraceFormula.groupSchemeL2RestrictedTraceFactorization
    (divisionAlgebraHeckeClassFiniteness_of_placeLevel hL) hJL hAn hunit hvw hv hw hsplit hsInf
    P χ hχ hSχ b hb hCST hD hS (fun p => (hirr p).1)
    (LocalRealization.isSquareIntegrable_of_isSupercuspidal hsc
      (P.localComponent_isUnitarizable hU v)) hsq hsc

end Langlands.Shimura.HarrisClozel
