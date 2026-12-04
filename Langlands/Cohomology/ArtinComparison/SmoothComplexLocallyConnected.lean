import Langlands.AlgebraicGeometry.PointManifold.Analytic.SmoothAffineManifold
import Langlands.AlgebraicGeometry.PointManifold.StandardSmoothNeighborhoods
import Langlands.AlgebraicGeometry.PointTopology.SchemeTopologyExistenceProofs
import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Mathlib.Analysis.Normed.Module.Connected

/-! # Local connectedness of smooth complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold (openOver_appTop)
open Langlands.AlgebraicGeometry.PointManifold.Analytic

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A smooth complex scheme has a smooth affine neighborhood of fixed relative dimension
at each scheme point. -/
theorem exists_affineOpen_smoothOfRelativeDimension (X : Over (Spec (.of ℂ)))
    [Smooth X.hom] (x : X.left) :
    ∃ (V : X.left.Opens) (n : ℕ), IsAffineOpen V ∧ x ∈ V ∧
      SmoothOfRelativeDimension n (openOver ℂ X V).hom := by
  obtain ⟨U, _, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth X.hom x
  have hU : U = ⊤ := by
    apply top_unique
    intro z _
    rw [← Subsingleton.elim (X.hom x) z]
    exact e hx
  subst U
  let Y := openOver ℂ X V
  have : IsAffine Y.left := hV
  have hStd : Y.hom.appTop.hom.IsStandardSmooth := by
    change (openOver ℂ X V).hom.appTop.hom.IsStandardSmooth
    rw [openOver_appTop]
    exact RingHom.isStandardSmooth_respectsIso.left _
      V.topIso.symm.commRingCatIsoToRingEquiv hs
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hStd.toAlgebra.out
  let := Y.hom.appTop.hom.toAlgebra
  have hRel : Y.hom.appTop.hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    ⟨⟨ι, σ, hσ, hι, P, rfl⟩⟩
  refine ⟨V, P.dimension, hV, hx, ?_⟩
  exact (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension P.dimension)).2
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hRel)

/-- The actual complex point space of every smooth complex scheme is locally connected. -/
theorem locallyConnectedSpace_complexPoints_of_smooth (X : Over (Spec (.of ℂ))) [Smooth X.hom] :
    LocallyConnectedSpace (complexPoints X) := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x W hW
  obtain ⟨V, n, hV, hx, hn⟩ :=
    exists_affineOpen_smoothOfRelativeDimension X (x.left (IsLocalRing.closedPoint ℂ))
  let Y := openOver ℂ X V
  have : IsAffine Y.left := hV
  have hLc : LocallyConnectedSpace (complexPoints Y) := by
    change @LocallyConnectedSpace (RingPoint ℂ Y ℂ) (schemePointTopology ℂ Y ℂ)
    rw [schemePointTopology_eq_affine]
    let := smoothAffineChartedSpace ℂ Y n hn
    exact ChartedSpace.locallyConnectedSpace (Fin n → ℂ) (RingPoint ℂ Y ℂ)
  have : IsOpenImmersion (openOverι ℂ X V).left := inferInstanceAs (IsOpenImmersion V.ι)
  let j : complexPoints Y → complexPoints X := (schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X V)
  have hj : IsOpenEmbedding j := isOpenEmbedding_schemePointMap ℂ ℂ (openOverι ℂ X V)
  have hr := (range_subset_open_iff_closedPoint ℂ X ℂ V x).mpr hx
  let y : complexPoints Y := openPointLift ℂ X ℂ V x hr
  have hy : j y = x := openPointMap_lift ℂ X ℂ V x hr
  have hpre : j ⁻¹' W ∈ 𝓝 y :=
    hj.continuous.continuousAt.preimage_mem_nhds (hy.symm ▸ hW)
  obtain ⟨N, hNW, hNo, hyN, hNc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hLc y (j ⁻¹' W) hpre
  exact ⟨j '' N, image_subset_iff.mpr hNW, hj.isOpenMap N hNo,
    ⟨y, hyN, hy⟩, hNc.image j hj.continuous.continuousOn⟩

end Langlands.Cohomology.ArtinComparison
