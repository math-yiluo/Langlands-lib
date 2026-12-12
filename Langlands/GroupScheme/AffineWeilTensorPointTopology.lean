import Langlands.GroupScheme.AffineWeilUnitGalois
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Evaluation topology on tensor-valued Weil restriction points -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry Langlands.Algebra Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace Langlands.GroupScheme.AffineWeil

universe u

variable (A B T : Type u) [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T]
  [Module.Finite A B] [Module.Projective A B]
  (G : GroupScheme (Spec (CommRingCat.of B))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [TopologicalSpace T] [TopologicalSpace (B ⊗[A] T)]

local instance restrictedTensorPointTopology :
    TopologicalSpace ((groupScheme A B G).affinePoints (CommAlgCat.of A T)) :=
  (groupScheme A B G).affinePointsTopologicalSpace (CommAlgCat.of A T)

local instance originalTensorPointTopology :
    TopologicalSpace (G.affinePoints (CommAlgCat.of B (B ⊗[A] T))) :=
  G.affinePointsTopologicalSpace (CommAlgCat.of B (B ⊗[A] T))

/-- The representing equivalence is continuous when each scalar tensor insertion is continuous. -/
theorem continuous_tensorPointsEquiv [ContinuousAdd (B ⊗[A] T)]
    (h : ∀ b : B, Continuous (fun t : T => b ⊗ₜ[A] t)) :
    Continuous (pointsEquiv A B G T) := by
  let D := WeilRestrictionFiniteType A B (AffineCoordinateRing B G.X)
  let W := groupScheme A B G
  let S := CommAlgCat.of A T
  let q : W.affinePoints S → AlgPoint A D T :=
    (spectrumAlgebraPointHomeomorph A T D) ∘ W.affinePointsRingPointHomeomorph S
  have hq : Continuous q :=
    (spectrumAlgebraPointHomeomorph A T D).continuous.comp
      (W.affinePointsRingPointHomeomorph S).continuous
  have hcoords (p : W.affinePoints S) : (q p).toAlgHom = affineRingPointEquiv A D T p := by
    change (spectrumAlgebraPointHomeomorph A T D (W.affinePointsRingPointHomeomorph S p)).toAlgHom = _
    rw [W.affinePointsRingPointHomeomorph_apply]
    rfl
  have htensor (z : B ⊗[A] D) : Continuous (fun p : W.affinePoints S =>
      Algebra.TensorProduct.lTensor (S := B) B (q p).toAlgHom z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b d =>
      change Continuous (fun p : W.affinePoints S => b ⊗ₜ[A] (q p) d)
      exact (h b).comp ((AlgPoint.continuous_eval d).comp hq)
    | add z w hz hw =>
      simp only [map_add]
      exact hz.add hw
  apply (G.continuous_affinePoints_iff (CommAlgCat.of B (B ⊗[A] T)) _).mpr
  intro c
  have heval (p : W.affinePoints S) :
      G.affinePointEvaluation (CommAlgCat.of B (B ⊗[A] T)) (pointsEquiv A B G T p) c =
        Algebra.TensorProduct.lTensor (S := B) B (q p).toAlgHom
          (WeilRestrictionFiniteType.universalPoint A B (AffineCoordinateRing B G.X) c) := by
    rw [← G.affineSchemePointEquiv_evaluation, ← AlgPoint.toAlgHom_apply,
      pointsEquiv_coordinates, WeilRestrictionFiniteType.homEquiv_apply, hcoords]
    rfl
  simp_rw [heval]
  exact htensor _

variable [IsTopologicalRing T] [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T]
  [IsTopologicalRing (B ⊗[A] T)] [T2Space (B ⊗[A] T)] [LocallyCompactSpace (B ⊗[A] T)]

/-- Over locally compact coefficient rings, the tensor-valued Weil comparison is a
multiplicative homeomorphism for the evaluation topologies. -/
def tensorPointsHomeomorph (h : ∀ b : B, Continuous (fun t : T => b ⊗ₜ[A] t)) :
    (groupScheme A B G).affinePoints (CommAlgCat.of A T) ≃ₜ*
      G.affinePoints (CommAlgCat.of B (B ⊗[A] T)) where
  toMulEquiv := pointsEquiv A B G T
  continuous_toFun := continuous_tensorPointsEquiv A B T G h
  continuous_invFun := by
    let W := groupScheme A B G
    let S := CommAlgCat.of A T
    let U := CommAlgCat.of B (B ⊗[A] T)
    let : IsTopologicalGroup (W.affinePoints S) := W.affinePointsIsTopologicalGroup S
    let : IsTopologicalGroup (G.affinePoints U) := G.affinePointsIsTopologicalGroup U
    let : LocallyCompactSpace (W.affinePoints S) := W.affinePointsLocallyCompactSpace S
    let : SecondCountableTopology (W.affinePoints S) := W.affinePointsSecondCountableTopology S
    let : LocallyCompactSpace (G.affinePoints U) := G.affinePointsLocallyCompactSpace U
    let : T2Space (G.affinePoints U) := G.affinePointsT2Space U
    let : BaireSpace (G.affinePoints U) := BaireSpace.of_t2Space_locallyCompactSpace
    let e := pointsEquiv A B G T
    exact e.toEquiv.continuous_symm_iff.mpr
      (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective (continuous_tensorPointsEquiv A B T G h))

end Langlands.GroupScheme.AffineWeil
