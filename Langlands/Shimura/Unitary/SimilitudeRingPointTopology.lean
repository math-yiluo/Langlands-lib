import Langlands.Shimura.Unitary.SimilitudePointTopology
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.AlgebraicGeometry.PointTopology.SchemePoints

/-! # Similitude scheme points with the scheme point topology -/

noncomputable section

set_option autoImplicit false

open CategoryTheory Topology
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution

universe u

variable {R A S : Type u} [CommRing R] [Ring A] [Algebra R A] [CommRing S]
  [Algebra R S] [TopologicalSpace S] [IsTopologicalRing S]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ R A) (σ : AlgebraInvolution R A)

/-- The points of the similitude group scheme with the scheme point topology are
homeomorphic to the similitudes of `S ⊗[R] A` with their unit topology. -/
def similitudeSchemePointHomeomorph :
    @Homeomorph (RingPoint R (SchemeModel.groupScheme b σ).X S) (σ.Points S)
      (schemePointTopology R (SchemeModel.groupScheme b σ).X S) _ := by
  let G := SchemeModel.groupScheme b σ
  let Sₐ := CommAlgCat.of (CommRingCat.of R) S
  let _ : TopologicalSpace Sₐ := (inferInstance : TopologicalSpace S)
  let _ : TopologicalSpace (G.affinePoints Sₐ) := G.affinePointsTopologicalSpace Sₐ
  let e := (G.affinePointsRingPointHomeomorph Sₐ).symm.trans
    (SchemeModel.affinePointsHomeomorph b σ (S := S)).toHomeomorph
  refine @Homeomorph.mk _ _ (schemePointTopology R G.X S) _ e.toEquiv ?_ ?_
  · rw [schemePointTopology_eq_affine]
    exact e.continuous
  · rw [schemePointTopology_eq_affine]
    exact e.symm.continuous

end Langlands.Shimura.AlgebraInvolution
