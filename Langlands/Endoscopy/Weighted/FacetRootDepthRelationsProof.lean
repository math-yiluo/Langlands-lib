import Langlands.Endoscopy.Weighted.FacetToralDetectionInputs
import Langlands.Endoscopy.Weighted.FacetBoundSeparation

/-! # Root depth inequalities for an adjoint translate of a chart filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard SubsystemMotion
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The root line thresholds of the transported filtration satisfy the
inequalities for opposite roots and for triples whose roots add. -/
theorem facetRootDepthRelations : FacetRootDepthRelationsStatement.{i,x,y,r,u} := by
  intro D R U k _ _ N hp hr F _ _ _ _ A B P C W hC v z q hb
  classical
  let H := fun (d : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))) =>
    C.splitBound v d (adjoint C.G (SeparableClosure F) z X)
  have hc : Compatible C H := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d X Y hx hy
      unfold H
      rw [map_add]
      exact FixesRational.splitBound_add C v hx hy
    · intro d X c hval hx
      unfold H
      rw [map_smul]
      exact FixesRational.splitBound_smul C v c (by simpa using hval) hx
    · intro d e X Y hx hy
      unfold H
      rw [Lie.adjoint_lie]
      exact splitBound_lie hp hr hC v hx hy
    · intro d T
      refine (hb d _).trans ?_
      rw [rootBound, LinearEquiv.symm_apply_apply]
      simp
  have hq (a : R) (d : ℚ) : H d (C.root a) ↔ d ≤ q a := by
    refine (hb d _).trans ?_
    rw [rootBound, Denominator.expand_symm_root]
    simp only [LinearMap.zero_apply, AddValuation.map_zero, le_top, implies_true, true_and]
    have ha : (((d - q a : ℚ) : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (1 : SeparableClosure F)
        ↔ d ≤ q a := by
      rw [AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe,
        Rat.cast_sub, sub_nonpos, Rat.cast_le]
    rw [← ha]
    refine ⟨fun h => by simpa using h a, fun h b => ?_⟩
    by_cases he : b = a
    · subst b
      simpa using h
    · simp [Pi.single_eq_of_ne he]
  exact ⟨hc.depth_opposite hq hp hr hC, hc.depth_sum hq hp hr hC⟩

end Langlands.Endoscopy.Weighted.Facet
