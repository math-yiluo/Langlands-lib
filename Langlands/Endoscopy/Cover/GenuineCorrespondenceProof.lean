import Langlands.Endoscopy.Cover.CorrespondenceNormalization
import Langlands.Endoscopy.Cover.ChiExistence
import Langlands.Endoscopy.Cover.DoubleCoverProof
import Langlands.Endoscopy.Cover.ChiParameterProof
import Langlands.Endoscopy.Cover.ZetaCompatibility

/-! # Genuine characters of the cover of a torus attached to a signed set -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w

/-- The ordinary induction normalization gives the ζ correspondence and the
unique normalized genuine correspondence, with unconditional χ-data existence. -/
theorem genuineCorrespondence : GenuineCorrespondenceStatement.{u,v,w} := by
  intro F K _ _ _ _ _ _ _ T hT hs R _ D
  have hx := D.exists_continuous_chi
  refine ⟨hx, ?_⟩
  intro W _ _ _ q hq art ha L hL hI
  have hz := CoverDatum.zetaCompatibility hq ha hI
  have hf := ChiParameterProof.chiParameter F K T R D W q hq art ha
  obtain ⟨_, _, _, _, _, hp, _⟩ := doubleCover F K T hT hs R D
  have hact : IsLocallyConstant D.act := IsLocallyConstant.of_discrete _
  exact ⟨hz, CoverDatum.existsUnique_correspondence hact hp hL hz hf hx⟩

end Langlands.Endoscopy.Cover
