import Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrderReductionProof
import Langlands.Ngo.Hitchin.UnitPowerBunAtlasProof
import Langlands.Ngo.Hitchin.ExtensionPresentationProof
import Langlands.Ngo.Hitchin.InducedNeutralLiftsProof

/-! # Lifted Picard charts for the norm and differences -/

universe u v w e

namespace Langlands.Ngo.Hitchin

/-- The given norm and difference maps both admit reduction atlases, with no
invertibility assumption on the order of the cover group. -/
theorem inducedReductionAtlasArbitraryOrder :
    InducedReductionAtlasArbitraryOrderStatement.{u, v, w, e} :=
  inducedReductionAtlasArbitraryOrderReduction.{u, v, w, e}
    unitPowerBunAtlas.{u, w} unitPowerBunAtlas.{u, max w v}
    extensionPresentation.{u} inducedNeutralLifts.{u, v, w, e}

end Langlands.Ngo.Hitchin
