import Langlands.Endoscopy.Cover.ChiDataComparisonReductionProof
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof
import Langlands.Endoscopy.Cover.AdmissibleSetProof
import Langlands.Endoscopy.Cover.CanonicalEmbeddingProof
import Langlands.Endoscopy.Cover.PinnedTitsProductProof
import Langlands.Endoscopy.Cover.RootChiParameterProof
import Langlands.Endoscopy.Cover.ChiParameterProof
import Langlands.Endoscopy.Cover.GenuineCorrespondenceProof

/-! # Classical χ-data witnesses and change of χ-data

The comparison of the Weil-group χ-data of the admissible double cover with
the classical χ-data of Langlands–Shelstad §2.5–2.6, in both directions of
`ChiComparisonLaw`, obtained from the reduction `chiDataComparisonReduction`
and the proofs of its seven inputs. -/

namespace Langlands.Endoscopy.Cover

universe u v w

/-- Kaletha, *On L-embeddings and double covers of tori over local fields*,
§§3.2, 3.4 and 4.1, compared with Langlands–Shelstad §§2.5–2.6.3: twists of the
canonical embedding by χ-data are exactly the classical χ-data embeddings, and
change of χ-data multiplies the twist by the ordinary cocycle of the ζ-data. -/
theorem chiDataComparison : ChiDataComparisonStatement.{u, v, w} :=
  chiDataComparisonReduction admissibleRoots admissibleCharacter ChiParameterProof.chiParameter
    rootChiParameter pinnedTitsProduct canonicalEmbedding genuineCorrespondence.{u, u, w}

end Langlands.Endoscopy.Cover
