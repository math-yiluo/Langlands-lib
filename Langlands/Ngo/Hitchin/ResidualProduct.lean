import Langlands.GroupScheme.Products
import Langlands.GroupScheme.SemidirectProduct
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.GroupScheme.TorsorQuotientAlgebraicProof
import Langlands.GroupScheme.TorsorQuotientChartProof
import Langlands.GroupScheme.TorsorQuotientStackProof

/-! # The residual action on a local scheme and the framed Picard group -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Data after dividing by local lattices whose framed gluing is trivial.
The two homomorphisms give gluing and changes of the chosen frame. -/
structure ResidualProduct (S : Scheme.{u}) where
  localGroup : GroupScheme S
  localSpace : Over S
  localAction : SchemeAction localGroup localSpace
  frames : GroupScheme S
  framed : CommGroupScheme S
  glue : localGroup.X ⟶ framed.X
  glue_mul : IsMonHom glue
  marking : frames.X ⟶ framed.X
  marking_mul : IsMonHom marking

namespace ResidualProduct

variable {S : Scheme.{u}} (R : ResidualProduct S) {T : Over S}
attribute [local instance] glue_mul marking_mul

/-- Residual local translations together with changes of the frame. -/
abbrev group : GroupScheme S := R.localGroup ⊗ R.frames

/-- The product before dividing by the residual action. -/
abbrev space : Over S := R.localSpace ⊗ R.framed.X

/-- The global factor translates by the inverse of gluing. -/
def shift : R.group.X ⟶ R.framed.X :=
  (snd R.localGroup.X R.frames.X ≫ R.marking) / (fst R.localGroup.X R.frames.X ≫ R.glue)

theorem shift_apply (k : T ⟶ R.group.X) :
    k ≫ R.shift = (k ≫ snd _ _ ≫ R.marking) / (k ≫ fst _ _ ≫ R.glue) :=
  GrpObj.comp_div _ _ _

theorem shift_mul : IsMonHom R.shift := by
  apply Semidirect.isMonHom_of_mul_comp
  intro U g h
  simp only [shift_apply, ← Category.assoc, MonObj.mul_comp, mul_div_mul_comm]

attribute [local instance] shift_mul

private def operation : R.group.X ⊗ R.space ⟶ R.space :=
  lift (R.localAction.act (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
    ((fst _ _ ≫ R.shift) * (snd _ _ ≫ snd _ _))

private theorem operation_apply (k : T ⟶ R.group.X) (p : T ⟶ R.space) :
    lift k p ≫ R.operation = lift (R.localAction.act (k ≫ fst _ _) (p ≫ fst _ _))
      ((k ≫ R.shift) * (p ≫ snd _ _)) := by
  simp only [operation, comp_lift, SchemeAction.naturality, MonObj.comp_mul,
    lift_fst_assoc, lift_snd_assoc]

/-- Action by local translation, inverse gluing and change of frame. -/
@[instance_reducible]
def action : SchemeAction R.group R.space :=
  schemeActionOfPointLaws (H := R.group) R.operation (by
    intro U p
    rw [operation_apply, MonObj.one_comp, MonObj.one_comp, SchemeAction.act_one, one_mul]
    simp) (by
    intro U k l p
    rw [operation_apply, operation_apply, operation_apply, MonObj.mul_comp, MonObj.mul_comp,
      SchemeAction.act_mul, lift_fst, lift_snd, mul_assoc])

theorem act_lift (d : T ⟶ R.localGroup.X) (m : T ⟶ R.frames.X)
    (y : T ⟶ R.localSpace) (z : T ⟶ R.framed.X) :
    R.action.act (lift d m) (lift y z) =
      lift (R.localAction.act d y) (((m ≫ R.marking) / (d ≫ R.glue)) * z) := by
  change lift _ _ ≫ R.operation = _
  rw [operation_apply, shift_apply, lift_fst, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd]

/-- Equations for an arrow of the residual action groupoid. -/
def Labels (y y' : T ⟶ R.localSpace) (z z' : T ⟶ R.framed.X) :=
  {p : (T ⟶ R.localGroup.X) × (T ⟶ R.frames.X) // R.localAction.act p.1 y = y' ∧
    (p.2 ≫ R.marking) * z = z' * (p.1 ≫ R.glue)}

/-- The second equation records a frame identification with the target
tensored by the gluing of the local translator. -/
def labelsEquiv (y y' : T ⟶ R.localSpace) (z z' : T ⟶ R.framed.X) :
    R.Labels y y' z z' ≃ {k : T ⟶ R.group.X // R.action.act k (lift y z) = lift y' z'} := by
  refine Equiv.subtypeEquiv (productPointsEquiv R.localGroup R.frames T).symm.toEquiv ?_
  rintro ⟨d, m⟩
  change _ ↔ R.action.act (lift d m) (lift y z) = _
  rw [act_lift, div_mul_eq_mul_div, ← div_eq_iff_eq_mul]
  constructor
  · rintro ⟨h, e⟩
    rw [h, e]
  · intro h
    exact ⟨by simpa using congrArg (fun f => f ≫ fst _ _) h,
      by simpa using congrArg (fun f => f ≫ snd _ _) h⟩

/-- Quotient by the residual scheme group, on all test schemes. -/
abbrev quotient : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1} :=
  letI := R.action
  QuotientObject.quotient R.group R.space

variable [IsAffineHom R.localGroup.X.hom] [IsAffineHom R.frames.X.hom]
  [Smooth R.localGroup.X.hom] [Smooth R.frames.X.hom]

instance affine_group : IsAffineHom R.group.X.hom := by
  change IsAffineHom (R.localGroup.X ⊗ R.frames.X).hom
  rw [Over.tensorObj_hom]
  have : IsAffineHom (Limits.pullback.fst R.localGroup.X.hom R.frames.X.hom) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  infer_instance

instance smooth_group : Smooth R.group.X.hom := by
  change Smooth (R.localGroup.X ⊗ R.frames.X).hom
  rw [Over.tensorObj_hom]
  infer_instance

variable [IsSeparated R.localSpace.hom] [IsSeparated R.framed.X.hom]

instance separated_space : IsSeparated R.space.hom := by
  unfold space
  rw [Over.tensorObj_hom]
  infer_instance

omit [Smooth R.localGroup.X.hom] [Smooth R.frames.X.hom] in
theorem affineDiagonal : HasAffineDiagonal R.quotient := by
  let := R.action
  exact quotientAffineDiagonalStatement R.group R.space

theorem artin : IsArtinStack R.quotient := by
  let := R.action
  exact QuotientObject.isArtinStack R.group R.space quotientStackStatement
    quotientAffineDiagonalStatement quotientChartStatement

end ResidualProduct
end Langlands.Ngo.Hitchin.DiscProduct
