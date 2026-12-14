import Langlands.GroupScheme.CocharacterTransport
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.AlgebraicGeometry.PointTopology.AffineBaseChangeTopologyProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Topology of base points after scalar extension -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.PointTopology

variable (A k : Type u) [CommRing A] [CommRing k] [Algebra A k]
  (G : GroupScheme (Spec (CommRingCat.of A))) [IsAffine G.X.left]
  [TopologicalSpace k] [IsTopologicalRing k]

local instance affineTopology : TopologicalSpace (Over.mk (Spec.algebraMap A k) ⟶ G.X) :=
  G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of A) k)

local instance baseTopology : TopologicalSpace (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
    ((Over.pullback (Spec.algebraMap A k)).mapGrp.obj G).X) :=
  rationalPointTopology k (ringBaseChange A k G.X)

/-- The pullback projection identifies the evaluation topology on rational points of
scalar extension with the evaluation topology on the original scheme tested over `k`. -/
def baseChangeBasePointsHomeomorph :
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ((Over.pullback (Spec.algebraMap A k)).mapGrp.obj G).X) ≃ₜ*
      (Over.mk (Spec.algebraMap A k) ⟶ G.X) := by
  let r := (ringPointBaseChangeEquiv A k k G.X).toHomeomorphOfIsInducing
    (isHomeomorph_ringPointBaseChangeEquiv A k k G.X).isInducing
  let _ := rationalPointTopology k (ringBaseChange A k G.X)
  let _ := G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of A) k)
  let e := ((rationalPointHomeomorph k (ringBaseChange A k G.X)).trans r.symm).trans
    (G.affinePointsRingPointHomeomorph (CommAlgCat.of (CommRingCat.of A) k)).symm
  have he : e.toEquiv = (baseChangeBasePointsEquiv (Spec.algebraMap A k) G).toEquiv := by
    apply Equiv.ext
    intro x
    apply Over.OverMorphism.ext
    change (e x).left = (baseChangeBasePointsEquiv (Spec.algebraMap A k) G x).left
    unfold e
    rw [Homeomorph.trans_apply, affinePointsRingPointHomeomorph_symm_apply]
    refine Eq.trans ?_ (baseChangeBasePointsEquiv_left (Spec.algebraMap A k) G x).symm
    exact (ringPointBaseChangeEquiv_symm_left A k k G.X
      (rationalPointEquiv k (ringBaseChange A k G.X) x)).trans
      (congrArg (fun f => f ≫ Limits.pullback.fst G.X.hom (Spec.algebraMap A k))
        (rationalPointEquiv_left k (ringBaseChange A k G.X) x))
  refine { toMulEquiv := baseChangeBasePointsEquiv (Spec.algebraMap A k) G
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · change Continuous (baseChangeBasePointsEquiv (Spec.algebraMap A k) G).toEquiv
    rw [← he]
    exact e.continuous
  · change Continuous (baseChangeBasePointsEquiv (Spec.algebraMap A k) G).toEquiv.symm
    rw [← he]
    exact e.symm.continuous

variable [LocallyOfFiniteType G.X.hom] [T2Space k] [LocallyCompactSpace k]
  [SecondCountableTopology k] {H : Type v} [Group H] [TopologicalSpace H]
  [ContinuousMul H] [BaireSpace H] [T2Space H]

theorem isHomeomorph_baseChangeBasePoints_trans
    (e : (Over.mk (Spec.algebraMap A k) ⟶ G.X) ≃* H) (h : Continuous e) :
    IsHomeomorph ((baseChangeBasePointsEquiv (Spec.algebraMap A k) G).trans e) := by
  let S := CommAlgCat.of (CommRingCat.of A) k
  let _ : IsTopologicalGroup (Over.mk (Spec.algebraMap A k) ⟶ G.X) := G.affinePointsIsTopologicalGroup S
  let _ : LocallyCompactSpace (Over.mk (Spec.algebraMap A k) ⟶ G.X) := G.affinePointsLocallyCompactSpace S
  let _ : SecondCountableTopology (Over.mk (Spec.algebraMap A k) ⟶ G.X) := G.affinePointsSecondCountableTopology S
  have he : IsHomeomorph e := ⟨h, e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective h, e.bijective⟩
  exact he.comp (baseChangeBasePointsHomeomorph A k G).toHomeomorph.isHomeomorph

end Langlands.GroupScheme
