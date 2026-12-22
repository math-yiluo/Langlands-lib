import Langlands.Endoscopy.Cover.AdmissibleCharacter
import Langlands.Endoscopy.Cover.ChiDataComparison

/-! # Reduction of the χ-data comparison to its inputs -/

noncomputable section

namespace Langlands.Endoscopy.Cover

universe u v w

/-- The comparison of LS §2.6 with Kaletha (4.1.1) follows from the root specialization of
χ-data, the signed character formulas, the χ-data parameter formulas, the root comparison of
cochains, the Tits product, the canonical embedding and the ζ-data compatibility of the
genuine correspondence. -/
def ChiDataComparisonReductionStatement : Prop :=
  AdmissibleRootsStatement.{u} → AdmissibleCharacterStatement.{u, u} →
    ChiParameterStatement.{u, u, w} → RootChiParameterStatement.{u, v, w} →
    PinnedTitsProductStatement.{u, v, w} → CanonicalEmbeddingStatement.{u, v, w} →
    GenuineCorrespondenceStatement.{u, u, w} → ChiDataComparisonStatement.{u, v, w}

end Langlands.Endoscopy.Cover
