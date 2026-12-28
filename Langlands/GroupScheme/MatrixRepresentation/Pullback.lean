import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.Dynamic.GeneralLinearBaseChange
import Langlands.GroupScheme.Descent.Data
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-! # Pullback of a matrix representation and its differential -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.MatrixRepresentation

variable {n : Type} [Fintype n] [DecidableEq n]

section Schemes

variable {R S T : CommRingCat.{u}} {G : GroupScheme (Spec R)}
  (ρ : MatrixRepresentation G n) (b : Spec S ⟶ Spec R)

/-- Pull back the representation and identify the pullback of GL with GL. -/
abbrev pullAlong : MatrixRepresentation ((GroupScheme.baseChange b).obj G) n :=
  MatrixRepresentation.baseChange ρ b

theorem isImmersion_pullAlong [IsImmersion ρ.hom.hom.left] :
    IsImmersion (ρ.pullAlong b).hom.hom.left := by
  have : IsImmersion ((GroupScheme.baseChange b).map ρ).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsImmersion) b _ inferInstance
  have : IsIso (GeneralLinear.baseChangeIso n b).hom.hom.hom.left :=
    ((Grp.forget _) ⋙ Over.forget _).map_isIso (GeneralLinear.baseChangeIso n b).hom
  change IsImmersion (((GroupScheme.baseChange b).map ρ).hom.hom.left ≫
    (GeneralLinear.baseChangeIso n b).hom.hom.hom.left)
  infer_instance

private theorem gl_comp (c : Spec T ⟶ Spec S) (d : Spec T ⟶ Spec R) (h : c ≫ b = d) :
    (GroupScheme.baseChange c).map (GeneralLinear.baseChangeIso n b).hom ≫
      (GeneralLinear.baseChangeIso n c).hom =
    (Descent.pullbackComparison b c d h (GeneralLinear.groupScheme n R)).hom ≫
      (GeneralLinear.baseChangeIso n d).hom := by
  refine hom_ext_points fun Z x => GeneralLinear.points_ext fun i j => ?_
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [GeneralLinear.pointsEquiv_comp_baseChangeIso_hom, baseChangePointsEquiv_comp,
    GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GeneralLinear.pointsEquiv_apply_apply, GeneralLinear.pointsEquiv_apply_apply]
  simp only [baseChangePointsEquiv_left, Over.comp_left, Category.assoc,
    Descent.pullbackComparison_hom_fst]
  rfl

theorem pullAlong_comp (c : Spec T ⟶ Spec S) (d : Spec T ⟶ Spec R) (h : c ≫ b = d) :
    (ρ.pullAlong b).pullAlong c =
      (Descent.pullbackComparison b c d h G).hom ≫ ρ.pullAlong d := by
  unfold pullAlong MatrixRepresentation.baseChange
  rw [Functor.map_comp, Category.assoc, gl_comp b c d h,
    Descent.pullbackComparison_naturality_assoc]

end Schemes

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {G : GroupScheme (Spec (CommRingCat.of R))} (ρ : MatrixRepresentation G n)
  (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "b" => algebraBaseMap R S
local notation "Gₛ" => Functor.obj (GroupScheme.baseChange b) G

/-- In the pullback representation an affine point keeps its matrix. -/
theorem affineMatrix_pullAlong (x : Lie.AffinePoints Gₛ A) :
    (ρ.pullAlong b).affineMatrix (CommAlgCat.of S A) x =
      ρ.affineMatrix (CommAlgCat.of R A) (Lie.affineBaseChangeEquiv R S G A x) := by
  have h (i j : n) : (ρ.pullAlong b).pointMatrix _ x i j =
      ρ.pointMatrix _ (Lie.affineBaseChangeEquiv R S G A x) i j := by
    simp only [pointMatrix_apply, pullAlong, MatrixRepresentation.baseChange,
      Grp.comp_hom_hom, ← Category.assoc]
    rw [GeneralLinear.pointsEquiv_comp_baseChangeIso_hom, baseChangePointsEquiv_comp,
      GeneralLinear.pointsEquiv_apply_apply, GeneralLinear.pointsEquiv_apply_apply,
      Over.comp_left, Over.comp_left, Lie.affineBaseChangeEquiv_left, baseChangePointsEquiv_left]
    rfl
  apply Units.ext
  ext i j
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).1
  specialize h i j
  rw [pointMatrix_eq_affineMatrix, pointMatrix_eq_affineMatrix] at h
  exact h

local instance pullbackAffine [IsAffineHom G.X.hom] : IsAffineHom (Gₛ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

/-- The differential has the same matrix on corresponding tangent vectors. -/
theorem kernelDifferential_pullAlong [IsAffineHom G.X.hom] (x : Additive (lieKernel Gₛ A)) :
    (ρ.pullAlong b).kernelDifferential A x =
      ρ.kernelDifferential A (Lie.kernelBaseChangeLinearEquiv R S G A x) :=
  congrArg GeneralLinear.DualNumber.coefficients
    (ρ.affineMatrix_pullAlong (S := S) (DualNumber A) x.toMul.val)

end Langlands.GroupScheme.MatrixRepresentation
