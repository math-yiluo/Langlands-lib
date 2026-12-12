import Langlands.Representation.RealReductive.CasimirMultiplier
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The quotient form of a Casimir form

The orthogonal complement of `𝔨` for a Casimir form `B` identifies with `𝔤/𝔨`.
In the Cartan splitting, the induced form on `𝔭` dominates `B|𝔭`.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (B : R.CasimirForm)

/-- The `B`-orthogonal complement of the compact Lie algebra. -/
def horizontalSubspace : Submodule ℝ R.lieAlgebra :=
  B.form.orthogonal R.realKAlgebra.toSubmodule

theorem isCompl_realKAlgebra_horizontalSubspace :
    IsCompl R.realKAlgebra.toSubmodule B.horizontalSubspace := by
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint B.isSymm.isRefl).2
  refine Submodule.disjoint_def.2 fun X hX hOrth => ?_
  by_contra hne
  exact (B.neg_of_mem_realKAlgebra X hX hne).ne
    (LinearMap.BilinForm.mem_orthogonal_iff.1 hOrth X hX)

/-- Projection onto the compact Lie algebra along its `B`-orthogonal complement. -/
def compactProjection : R.lieAlgebra →ₗ[ℝ] R.realKAlgebra.toSubmodule :=
  Submodule.projectionOnto _ _ B.isCompl_realKAlgebra_horizontalSubspace

/-- The orthogonal representative of a Cartan direction in `𝔤/𝔨`. -/
def horizontalLift : R.pSpace ≃ₗ[ℝ] B.horizontalSubspace :=
  (Submodule.quotientEquivOfIsCompl _ _ R.isCompl_realKAlgebra_pSpace).symm.trans
    (Submodule.quotientEquivOfIsCompl _ _ B.isCompl_realKAlgebra_horizontalSubspace)

theorem horizontalLift_projectionOnto (Y : R.lieAlgebra) :
    B.horizontalLift (Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm Y) =
      Submodule.projectionOnto _ _ B.isCompl_realKAlgebra_horizontalSubspace.symm Y := by
  rw [← Submodule.quotientEquivOfIsCompl_apply_mk R.isCompl_realKAlgebra_pSpace,
    ← Submodule.quotientEquivOfIsCompl_apply_mk B.isCompl_realKAlgebra_horizontalSubspace]
  change (Submodule.quotientEquivOfIsCompl _ _ B.isCompl_realKAlgebra_horizontalSubspace)
    ((Submodule.quotientEquivOfIsCompl _ _ R.isCompl_realKAlgebra_pSpace).symm
      ((Submodule.quotientEquivOfIsCompl _ _ R.isCompl_realKAlgebra_pSpace) (Submodule.Quotient.mk Y))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem compactProjection_add_horizontalLift (X : R.pSpace) :
    (B.compactProjection X : R.lieAlgebra) + (B.horizontalLift X : R.lieAlgebra) = X := by
  have hlift :
      B.horizontalLift X =
        Submodule.projectionOnto _ _ B.isCompl_realKAlgebra_horizontalSubspace.symm X := by
    simpa only [Submodule.projectionOnto_apply_left] using B.horizontalLift_projectionOnto X
  rw [hlift]
  exact Submodule.projection_add_projection_eq_self B.isCompl_realKAlgebra_horizontalSubspace _

/-- The form induced on `𝔭` by the orthogonal realization of `𝔤/𝔨`. -/
def horizontalForm : LinearMap.BilinForm ℝ R.pSpace :=
  B.form.compl₁₂ (B.horizontalSubspace.subtype.comp B.horizontalLift.toLinearMap)
    (B.horizontalSubspace.subtype.comp B.horizontalLift.toLinearMap)

theorem horizontalForm_isSymm : B.horizontalForm.IsSymm :=
  ⟨fun X Y => B.isSymm.eq (B.horizontalLift X) (B.horizontalLift Y)⟩

/-- The quotient form is the Schur complement of the compact block of `B`. -/
theorem horizontalForm_eq_sub (X Y : R.pSpace) :
    B.horizontalForm X Y = B.form X Y - B.form (B.compactProjection X) (B.compactProjection Y) := by
  have hXY : B.form (B.compactProjection X) (B.horizontalLift Y) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.1 (B.horizontalLift Y).property _
      (B.compactProjection X).property
  have hYX : B.form (B.horizontalLift X) (B.compactProjection Y) = 0 :=
    (B.isSymm.eq _ _).trans
      (LinearMap.BilinForm.mem_orthogonal_iff.1 (B.horizontalLift X).property _
        (B.compactProjection Y).property)
  have hadd :
      B.form X Y = B.form (B.compactProjection X) (B.compactProjection Y) + B.horizontalForm X Y :=
    calc
      B.form X Y =
          B.form ((B.compactProjection X : R.lieAlgebra) + B.horizontalLift X)
            ((B.compactProjection Y : R.lieAlgebra) + B.horizontalLift Y) :=
        congrArg₂ (fun x y => B.form x y) (B.compactProjection_add_horizontalLift X).symm
          (B.compactProjection_add_horizontalLift Y).symm
      _ = _ := by
        simp only [map_add, LinearMap.add_apply, hXY, hYX, add_zero, zero_add]
        rfl
  linarith

theorem form_self_le_horizontalForm (X : R.pSpace) :
    B.form X X ≤ B.horizontalForm X X := by
  rw [B.horizontalForm_eq_sub]
  have h : B.form (B.compactProjection X) (B.compactProjection X) ≤ 0 := by
    by_cases hz : (B.compactProjection X : R.lieAlgebra) = 0
    · simp [hz]
    · exact (B.neg_of_mem_realKAlgebra _ (B.compactProjection X).property hz).le
  linarith

/-- The `B`-square of the Cartan projection is bounded by the `B`-square of the orthogonal projection. -/
theorem form_pSpace_projection_le_horizontal_projection (Y : R.lieAlgebra) :
    let X := Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm Y
    let H := Submodule.projectionOnto _ _ B.isCompl_realKAlgebra_horizontalSubspace.symm Y
    B.form X X ≤ B.form H H := by
  dsimp only
  rw [← B.horizontalLift_projectionOnto]
  exact B.form_self_le_horizontalForm _

theorem horizontalForm_self_pos {X : R.pSpace} (hX : X ≠ 0) : 0 < B.horizontalForm X X :=
  (B.pos_of_mem_pSpace X X.property (fun h => hX (Subtype.ext h))).trans_le
    (B.form_self_le_horizontalForm X)

/-- The orthogonal complement of the compact Lie algebra is positive definite. -/
theorem form_self_pos_of_mem_horizontalSubspace {Y : R.lieAlgebra}
    (hY : Y ∈ B.horizontalSubspace) (hne : Y ≠ 0) : 0 < B.form Y Y := by
  obtain ⟨X, hX⟩ := B.horizontalLift.surjective ⟨Y, hY⟩
  have hXne : X ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hX
    exact hne (congrArg Subtype.val hX.symm)
  have h := B.horizontalForm_self_pos hXne
  change 0 < B.form (B.horizontalLift X) (B.horizontalLift X) at h
  simpa only [hX] using h

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
