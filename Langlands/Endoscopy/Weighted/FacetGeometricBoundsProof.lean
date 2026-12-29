import Langlands.Endoscopy.Weighted.FacetGeometricDepth
import Langlands.Endoscopy.Weighted.FacetBoundSeparation
import Langlands.Endoscopy.Weighted.FacetBoundCoordinates
import Langlands.Endoscopy.Weighted.FacetAdjointLattice
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof

/-! # Geometric subgroup motion and the ambient filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {v w : ToralPoint D ℚ}

local notation "K" => SeparableClosure F

/-- Restricting the transported filtration to the subgroup gives the
subgroup filtration at the endpoint. -/
theorem moved_map {h : S ⊆ R} {j : M.G ⟶ C.G} (hj : C.Restricts M h j)
    {u : Lie.AffinePoints M.G K}
    (hu : ∀ d X, M.splitBound w d (adjoint M.G K u X) ↔ M.splitBound v d X)
    (d : ℚ) (X : Additive (lieKernel M.G K)) :
    C.splitBound v d (adjoint C.G K (u ≫ j.hom.hom)⁻¹ (Lie.targetMapLinear j K X)) ↔ M.splitBound w d X := by
  rw [← GrpObj.inv_comp, ← lieKernelHomLinear_adjoint, hj.splitBound_map_iff,
    ← hu, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- Geometric subgroup motion gives all the root offsets of the ambient
filtration, with the inequalities and subsystem values needed for reconstruction. -/
theorem geometricBoundsStatement : GeometricBoundsStatement.{i,x,y,r,u} := by
  intro D R S U k _ _ N hp hr F _ _ _ _ A B P C M W hC h j hj v w u hu
  classical
  let g : Lie.AffinePoints C.G (SeparableClosure F) := u ≫ j.hom.hom
  let H (d : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))) :=
    C.splitBound v d (adjoint C.G (SeparableClosure F) g⁻¹ X)
  have hc : Compatible C H := by
    constructor
    · intro d X Y hx hy
      unfold H
      rw [map_add]
      exact C.splitBound_add_vectors hx hy
    · intro d X z hz hx
      unfold H
      rw [map_smul]
      exact C.splitBound_smul_of_nonneg hz hx
    · intro d e X Y hx hy
      unfold H
      rw [Lie.adjoint_lie]
      exact splitBound_lie hp hr hC v hx hy
    · intro d T
      unfold H g
      rw [← hj.map_toral, moved_map hj hu, Chart.splitBound, LinearEquiv.symm_apply_apply]
      simp
  have hq : ∀ a : R, ∃ q : ℚ, ∀ d, H d (C.root a) ↔ d ≤ q := by
    intro a
    apply exists_vector_depth C v (X := adjoint C.G (SeparableClosure F) g⁻¹ (C.root a))
    intro he
    apply C.root_ne_zero a
    have e := congrArg (adjoint C.G (SeparableClosure F) g) he
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_zero] at e
  choose q hq using hq
  have hline (a : R) (d : ℚ) (z : SeparableClosure F) : H d (z • C.root a) ↔
      (((d - q a : ℚ) : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F (SeparableClosure F) z := by
    unfold H
    rw [map_smul]
    exact depth_line (X := adjoint C.G (SeparableClosure F) g⁻¹ (C.root a))
      (C := C) (v := v) (hq a) d z
  have hm (d : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))) :
      rootBound C q d (adjoint C.G (SeparableClosure F) g X) ↔ C.splitBound v d X := by
    rw [hc.rootBound_iff hp hr q hline]
    unfold H
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine ⟨q, hc.depth_opposite hq hp hr hC, hc.depth_sum hq hp hr hC,
    nonneg_sum C g v q (fun d X => (hm d X).mpr), ?_, hm⟩
  intro a
  have he (d : ℚ) : d ≤ q (Set.inclusion h a) ↔ d ≤ w (D.datum.root a) := by
    rw [← hq, ← hj.map_root]
    unfold H g
    rw [moved_map hj hu, M.splitBound_root_iff]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
