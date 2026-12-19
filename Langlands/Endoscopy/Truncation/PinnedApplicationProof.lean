import Langlands.Endoscopy.Truncation.PinnedApplication
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Langlands.Endoscopy.Truncation.EquivarianceProof
import Langlands.Endoscopy.Truncation.SplitCentreProof
import Langlands.Endoscopy.Truncation.PinnedEquivarianceProof
import Langlands.Endoscopy.Truncation.KernelComparisonProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # Pinned and ordinary truncation on the automorphic quotient for GL: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear Global AdelicGroupPoints
  GeneralLinearStandardFamily Aubert.General.RationalPointFamily.GL

/-- The application follows from the geometric and operator comparison for the pinned
involution and from the equivariance, split-centre and kernel comparison theorems. -/
theorem pinnedApplication_of (hT : PinnedTransportStatement.{0})
    (hE : EquivarianceStatement.{0}) (hS : SplitCentreStatement)
    (hC : KernelComparisonStatement) : PinnedApplicationStatement := by
  intro F _ _ n G i hG hi hK hρ
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hν := upperCocharacter_generic F n
  refine ⟨?_, ?_⟩
  · obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG _ i hi
    exact ⟨D⟩
  obtain ⟨e, he, hr⟩ := pinnedBlocks (CommRingCat.of F) n
  refine ⟨e, he, hr, fun D => ?_⟩
  intro b w
  have hc : Compatible hG hi D hK hρ e (reverseCharacter F n) w := hT.1 F n e he hr D
  have hrefl := compatible_refl hG hi D hK hρ
  have hS' := hS hG hi hν D hK hρ (Iso.refl G)
  have hC' := hC hG hi hν D hK hρ (Iso.refl G) _ _ hrefl
  rw [adelicPointsIso_refl] at hS' hC'
  exact ⟨hc, hT.2 F n e he hr D, hS hG hi hν D hK hρ e, hC hG hi hν D hK hρ e _ _ hc,
    (hE hG hi hν D hK hρ).2, hS', hC'⟩

/-- Twisted and ordinary Arthur truncation for `GL n` on the split-centre quotient over a
number field: the unconditional form of `pinnedApplication_of`. -/
theorem pinnedApplication : PinnedApplicationStatement :=
  pinnedApplication_of pinnedTransport.{0} equivariance.{0} splitCentre kernelComparison

end Langlands.Endoscopy.Truncation
