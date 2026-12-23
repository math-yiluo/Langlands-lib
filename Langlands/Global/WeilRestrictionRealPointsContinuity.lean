import Langlands.Global.AdelicWeilRestrictionArchimedean
import Langlands.Global.AdelicTorusOpenImage
import Langlands.GroupScheme.AffinePointTopology
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily

/-! # Continuity of the real points of a number-field Weil restriction -/

noncomputable section

namespace Langlands.Global.AdelicWeilRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Algebra Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj _root_.TensorProduct

set_option backward.isDefEq.respectTransparency false

/-- The real numbers as a commutative `ℚ`-algebra, with their usual topology. -/
instance realCommAlgTopology : TopologicalSpace (CommAlgCat.of (CommRingCat.of ℚ) ℝ) :=
  inferInstanceAs (TopologicalSpace ℝ)

/-- Real points of a group scheme over `ℚ` carry the coordinate-evaluation topology. -/
instance realPointsTopology (H : GroupScheme (Spec (CommRingCat.of ℚ))) :
    TopologicalSpace (H.affinePoints (CommAlgCat.of (CommRingCat.of ℚ) ℝ)) :=
  GroupScheme.affinePointsTopologicalSpace H (CommAlgCat.of (CommRingCat.of ℚ) ℝ)

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Every coordinate of a real point of the Weil restriction depends continuously on the point. -/
theorem continuous_weilCoordinate (w : WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X)) :
    Continuous (fun p : (AffineWeil.groupScheme ℚ F G).affinePoints
        (CommAlgCat.of (CommRingCat.of ℚ) ℝ) =>
      affineRingPointEquiv ℚ (WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X)) ℝ p w) := by
  let e₁ : (AffineWeil.groupScheme ℚ F G).affinePoints (CommAlgCat.of (CommRingCat.of ℚ) ℝ) ≃ₜ
      RingPoint ℚ (ringTest ℚ (WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X))) ℝ :=
    (AffineWeil.groupScheme ℚ F G).affinePointsRingPointHomeomorph
      (CommAlgCat.of (CommRingCat.of ℚ) ℝ)
  refine ((AlgPoint.continuous_eval w).comp ((e₁.trans (spectrumAlgebraPointHomeomorph ℚ ℝ
    (WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X)))).continuous)).congr ?_
  intro p
  change (spectrumAlgebraPointEquiv ℚ ℝ _ (((AffineWeil.groupScheme ℚ F G).affinePointsRingPointHomeomorph
    (CommAlgCat.of (CommRingCat.of ℚ) ℝ)) p)) w = _
  rw [affinePointsRingPointHomeomorph_apply]
  rfl

/-- Tensor coordinates of a real point, read in the infinite adeles, are continuous. -/
theorem continuous_realTensorEquiv_lTensor
    (z : F ⊗[ℚ] WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X)) :
    Continuous (fun p : (AffineWeil.groupScheme ℚ F G).affinePoints
        (CommAlgCat.of (CommRingCat.of ℚ) ℝ) =>
      realTensorEquiv F (Algebra.TensorProduct.lTensor (S := F) F
        (affineRingPointEquiv ℚ (WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X)) ℝ p)
          z)) := by
  induction z with
  | tmul b w =>
    apply continuous_pi
    intro v
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change Continuous fun p => realTensorRingEquiv F (b ⊗ₜ[ℚ] _) v
    simp only [realTensorRingEquiv_tmul]
    exact continuous_const.mul
      ((PositiveRealIdeles.continuous_realEmbedding F v).comp (continuous_weilCoordinate F G w))
  | add z w hz hw =>
    simp only [map_add]
    exact hz.add hw

/-- The real points of the Weil restriction map continuously onto the infinite adelic points. -/
theorem continuous_realPointsEquiv : Continuous (realPointsEquiv F G) := by
  apply (GroupScheme.continuous_affinePoints_iff G
    (CommAlgCat.of (CommRingCat.of F) (InfiniteAdeles F)) _).mpr
  intro a
  refine (continuous_realTensorEquiv_lTensor F G
    (WeilRestrictionFiniteType.universalPoint ℚ F (AffineCoordinateRing F G.X) a)).congr ?_
  intro p
  let : TopologicalSpace (CommAlgCat.of (CommRingCat.of F) (F ⊗[ℚ] ℝ)) := ⊥
  have h := congrArg (fun f => f a) (AffineWeil.pointsEquiv_coordinates ℚ F G ℝ p)
  simp only [WeilRestrictionFiniteType.homEquiv_apply] at h
  symm
  rw [realPointsEquiv_apply, affinePointEvaluation_map,
    ← affinePointsRingPointHomeomorph_evaluation, affinePointsRingPointHomeomorph_apply]
  exact congrArg (realTensorEquiv F) h

end Langlands.Global.AdelicWeilRestriction
