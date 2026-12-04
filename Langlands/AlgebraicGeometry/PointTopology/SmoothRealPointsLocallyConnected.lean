import Langlands.AlgebraicGeometry.PointManifold.Analytic.StandardSmoothRegularCharts
import Langlands.AlgebraicGeometry.PointManifold.StandardSmoothNeighborhoods
import Langlands.AlgebraicGeometry.PointTopology.SchemeTopologyExistenceProofs
import Mathlib.Topology.Connected.LocallyConnected

/-! # Local connectedness of smooth real points -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Topology Filter
open _root_.AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.PointTopology

open PointManifold

private theorem standardSmooth_coordinateAlgebra_of_appTop (X : Over (Spec (CommRingCat.of ℝ)))
    [IsAffine X.left] (h : X.hom.appTop.hom.IsStandardSmooth) :
    Algebra.IsStandardSmooth ℝ (AffineCoordinateRing ℝ X) := by
  apply RingHom.isStandardSmooth_algebraMap.mp
  change (affineCoordinateMap ℝ X).IsStandardSmooth
  rw [affineCoordinateMap_eq_appTop]
  exact RingHom.isStandardSmooth_respectsIso.right X.hom.appTop.hom
    (Scheme.ΓSpecIso (CommRingCat.of ℝ)).symm.commRingCatIsoToRingEquiv h

/-- The actual real point topology of a smooth real scheme is locally connected.
The argument uses local affine regular charts, whose dimension may depend on the point. -/
theorem locallyConnectedSpace_smoothRealPoints (X : Over (Spec (CommRingCat.of ℝ))) [Smooth X.hom] :
    letI : TopologicalSpace (RingPoint ℝ X ℝ) := schemePointTopology ℝ X ℝ
    LocallyConnectedSpace (RingPoint ℝ X ℝ) := by
  let _ : TopologicalSpace (RingPoint ℝ X ℝ) := schemePointTopology ℝ X ℝ
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro p W hW
  let x := p.left (IsLocalRing.closedPoint ℝ)
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth X.hom x
  have he : U = ⊤ := by
    apply top_unique
    intro y _
    exact (Subsingleton.elim (X.hom x) y) ▸ e hx
  subst U
  let Y := openOver ℝ X V
  have : IsAffine Y.left := hV
  have htop : Y.hom.appTop.hom.IsStandardSmooth := by
    rw [openOver_appTop]
    exact RingHom.isStandardSmooth_respectsIso.left _
      V.topIso.symm.commRingCatIsoToRingEquiv hs
  have hstd := standardSmooth_coordinateAlgebra_of_appTop Y htop
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hstd.out
  let _ := hσ
  let _ := hι
  let q := openPointLift ℝ X ℝ V p ((range_subset_open_iff_closedPoint ℝ X ℝ V p).mpr hx)
  have hq : openPointMap ℝ X ℝ V q = p := openPointMap_lift ℝ X ℝ V p _
  obtain ⟨C, hC⟩ := Analytic.exists_regularChart_of_standardSmooth
    (P.isStandardSmoothOfRelativeDimension rfl) q
  let S := C.homeomorph.source
  let T := C.homeomorph.target
  let homeo : S ≃ₜ T := C.homeomorph.toHomeomorphSourceTarget
  have : LocallyConnectedSpace T := C.homeomorph.open_target.locallyConnectedSpace
  have : LocallyConnectedSpace S := homeo.isOpenEmbedding.locallyConnectedSpace
  let ιS (r : S) : RingPoint ℝ X ℝ := openPointMap ℝ X ℝ V r.1
  have : IsOpenImmersion (openOverι ℝ X V).left := inferInstanceAs (IsOpenImmersion V.ι)
  have hY := isOpenEmbedding_schemePointMap ℝ ℝ (openOverι ℝ X V)
  rw [schemePointTopology_eq_affine ℝ Y ℝ] at hY
  have hi : IsOpenEmbedding ιS := hY.comp C.homeomorph.open_source.isOpenEmbedding_subtypeVal
  let z : S := ⟨q, hC⟩
  have hz : ιS z = p := hq
  have hn : ιS ⁻¹' W ∈ 𝓝 z := hi.continuous.continuousAt (hz.symm ▸ hW)
  obtain ⟨V', hsub, hV', hzV', hc⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) z _ hn
  refine ⟨ιS '' V', Set.image_subset_iff.mpr hsub, hi.isOpenMap _ hV', ⟨z, hzV', hz⟩, ?_⟩
  exact hc.image _ hi.continuous.continuousOn

end Langlands.AlgebraicGeometry.PointTopology
