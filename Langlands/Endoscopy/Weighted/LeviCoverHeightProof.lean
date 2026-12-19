import Langlands.Endoscopy.Weighted.LeviCoverHeightReduction
import Langlands.Endoscopy.Weighted.LeviCoverCharacterProof
import Langlands.Endoscopy.Weighted.LeviCoverPositionProof
import Langlands.GroupScheme.IntegralModel.CoverLeviModelReduction
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelProof
import Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModelProof

/-! # Actual heights on the preimages of face Levi subgroups in the simply connected cover -/

namespace Langlands.Endoscopy.Weighted

universe u v w w'

/-- **Actual Iwasawa heights on `L_sc`** (Waldspurger, Math. Ann. 343 (2009), §4.4,
pp. 144–147): the preimage `L_sc` of a face Levi subgroup `L_Q` in the simply connected cover
carries actual height data with Levi subgroup `R_sc` and hyperspecial subgroup
`K_SC ∩ L_sc(F)`, compatible with the actual heights on `L_Q`. -/
theorem leviCoverHeight : LeviCoverHeightStatement.{u, v, w, w'} :=
  leviCoverHeightReduction
    ⟨leviCoverPositionReduction
        (GroupScheme.coverLeviModelReduction GroupScheme.simplyConnectedCoverModel
          GroupScheme.IntegralModel.torusCentralizerTorusModel),
      leviCoverCharacter⟩

end Langlands.Endoscopy.Weighted
