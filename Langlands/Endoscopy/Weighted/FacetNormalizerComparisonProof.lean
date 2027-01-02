import Langlands.Endoscopy.Weighted.FacetCoverGeneratorsProof
import Langlands.Endoscopy.Weighted.FacetCoverPairing
import Langlands.Endoscopy.Weighted.FacetCoverTwist
import Langlands.Endoscopy.Weighted.FacetNormalizerComparison

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard CoverComparison
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

theorem comparison_of_generators (hg : FacetCoverGeneratorsStatement.{i,x,y,r,u})
    (hg' : FacetCoverGeneratorsStatement.{i,x,y,r,v}) :
    FacetNormalizerComparisonStatement.{i,x,y,r,u,v} := by
  intro D R k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hC hE hCt hEt
    H J _ H' J' _ d π d' π' h h'
  let β := (Module.finBasis ℤ (Chart.corootModule R)).reindex (Equiv.ulift.{i}).symm
  obtain ⟨S⟩ := hg C d π h β
  obtain ⟨T⟩ := hg' E d' π' h' β
  have hs := signs S T hp hr hC hE
  obtain ⟨m⟩ := link_exists hs
  let := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  let := h'.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  obtain ⟨b, hb, hbT, hbw, htw⟩ := correction hs m hCt hEt hp hr
  refine ⟨m.M, m.φ, b, tame_normalizer S hCt ?_ ?_, hb, hbw, htw,
    fun δ a => paired_link hs m a _ (hbT δ)⟩
  · intro z
    obtain ⟨a, ha, -⟩ := m.tor z
    exact ha ▸ a.property
  · intro j
    obtain ⟨a, ha, -⟩ := link_lift m j
    exact ha ▸ a.property

/-- The two tame normalizers correspond after twisting the second Galois action. -/
theorem facetNormalizerComparison : FacetNormalizerComparisonStatement.{i,x,y,r,u,v} :=
  comparison_of_generators facetCoverGenerators facetCoverGenerators

end Langlands.Endoscopy.Weighted.Facet
