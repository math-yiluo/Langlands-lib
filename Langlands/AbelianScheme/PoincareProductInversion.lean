import Langlands.AlgebraicGeometry.Picard.PoincareDiagonalClasses
import Langlands.AbelianScheme.ProductAbelianScheme

/-! # The Poincaré bundle on the product under the two inversions -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Picard.LineBundle (IsoClasses isoClass pullbackHom)

section Generic

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G H : C) [GrpObj G] [GrpObj H]

omit [GrpObj G] in
lemma lift_comp_lift_inv_snd :
    lift (fst G H) (snd G H ≫ ι) ≫ lift (fst G H) (snd G H ≫ ι) = 𝟙 (G ⊗ H) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst, Category.id_comp]
  · rw [Category.assoc, lift_snd, ← Category.assoc, lift_snd, Category.id_comp]
    change ((snd G H)⁻¹)⁻¹ = snd G H
    exact inv_inv _

omit [GrpObj H] in
lemma lift_comp_lift_inv_fst :
    lift (fst G H ≫ ι) (snd G H) ≫ lift (fst G H ≫ ι) (snd G H) = 𝟙 (G ⊗ H) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, Category.id_comp]
    change ((fst G H)⁻¹)⁻¹ = fst G H
    exact inv_inv _
  · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]

lemma lift_inv_fst_comm_lift_inv_snd :
    lift (fst G H ≫ ι) (snd G H) ≫ lift (fst G H) (snd G H ≫ ι) =
      lift (fst G H) (snd G H ≫ ι) ≫ lift (fst G H ≫ ι) (snd G H) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← Category.assoc, lift_fst]
  · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, ← Category.assoc, lift_snd, lift_snd]

end Generic

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
variable {S : Scheme.{u}} (A : AbelianScheme S)
variable (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
variable (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (evaluationA : Langlands.Scheme.Modules.tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
  structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (stability : PicardZeroPullbackStatement.{u})
variable (composition : PullbackTensorCompositionStatement.{u})
variable (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
variable (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
variable (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
variable (symmetry : PullbackTensorSymmetryStatement.{u})

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry

/-- The Poincaré line bundle on the product abelian scheme `A × A^∨`: the
pullback of the Poincaré family along the pair (second, first projection). -/
def poincareOnProduct : LineBundle (A.X ⊗ (DA).X).left :=
  (LineBundle.pullback (pairOver A (snd A.X (DA).X) (fst A.X (DA).X)).left).obj
    ((RigidifiedLineBundle.forget _).obj (poincareFamily A hA))

/-- Inversion on the dual factor of the product. -/
def dualFactorInversion : A.X ⊗ (DA).X ⟶ A.X ⊗ (DA).X :=
  lift (fst A.X (DA).X) (snd A.X (DA).X ≫ ι[(DA).X])

/-- Inversion on the first factor of the product. -/
def firstFactorInversion : A.X ⊗ (DA).X ⟶ A.X ⊗ (DA).X :=
  lift (fst A.X (DA).X ≫ ι[A.X]) (snd A.X (DA).X)

local notation "𝒫" => poincareOnProduct preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "σD" => dualFactorInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "σA" => firstFactorInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry

lemma dualFactorInversion_fst : σD ≫ fst A.X (DA).X = fst A.X (DA).X := lift_fst _ _

lemma dualFactorInversion_snd : σD ≫ snd A.X (DA).X = snd A.X (DA).X ≫ ι[(DA).X] := lift_snd _ _

lemma firstFactorInversion_fst : σA ≫ fst A.X (DA).X = fst A.X (DA).X ≫ ι[A.X] := lift_fst _ _

lemma firstFactorInversion_snd : σA ≫ snd A.X (DA).X = snd A.X (DA).X := lift_snd _ _

/-- The inversion of the dual factor is an involution. -/
lemma dualFactorInversion_involutive : σD ≫ σD = 𝟙 _ :=
  lift_comp_lift_inv_snd A.X (DA).X

/-- The inversion of the first factor is an involution. -/
lemma firstFactorInversion_involutive : σA ≫ σA = 𝟙 _ :=
  lift_comp_lift_inv_fst A.X (DA).X

/-- The two inversions commute. -/
lemma firstFactorInversion_comm : σA ≫ σD = σD ≫ σA :=
  lift_inv_fst_comm_lift_inv_snd A.X (DA).X

lemma isoClass_poincareOnProduct :
    isoClass preservation (𝒫) =
      familyPointClass preservation A (poincareFamily A hA) (snd A.X (DA).X) (fst A.X (DA).X) :=
  rfl

private lemma familyPointClass_one_left {Z : Over S} (x : Z ⟶ A.X) :
    familyPointClass preservation A (poincareFamily A hA) (1 : Z ⟶ (DA).X) x = 1 := by
  have h := familyPointClass_poincareFamily_mul_left preservation A hA geometryA MA evaluationA
    stability composition unitCoherence associativity comparison symmetry
    (1 : Z ⟶ (DA).X) 1 x
  rw [mul_one] at h
  exact left_eq_mul.mp h

/-- Pulling back the Poincaré bundle on the product by the inversion of the
dual factor gives its inverse. -/
theorem nonempty_dualFactorInversion_tensor_iso :
    Nonempty (LineBundle.tensor preservation ((LineBundle.pullback (σD).left).obj (𝒫)) (𝒫) ≅
      LineBundle.trivial _) := by
  have hcl : isoClass preservation ((LineBundle.pullback (σD).left).obj (𝒫)) =
      familyPointClass preservation A (poincareFamily A hA) (σD ≫ snd A.X (DA).X)
        (σD ≫ fst A.X (DA).X) := by
    rw [familyPointClass_comp preservation A (poincareFamily A hA) (σD) (snd A.X (DA).X)
      (fst A.X (DA).X)]
    exact (LineBundle.pullbackHom_isoClass (preservation := preservation) (σD).left (𝒫)).symm
  have h₁ : σD ≫ snd A.X (DA).X = (snd A.X (DA).X)⁻¹ := lift_snd _ _
  have h₂ : σD ≫ fst A.X (DA).X = fst A.X (DA).X := lift_fst _ _
  have key : familyPointClass preservation A (poincareFamily A hA) (σD ≫ snd A.X (DA).X)
      (σD ≫ fst A.X (DA).X) * familyPointClass preservation A (poincareFamily A hA)
        (snd A.X (DA).X) (fst A.X (DA).X) = 1 :=
    (congrArg (· * familyPointClass preservation A (poincareFamily A hA) (snd A.X (DA).X)
        (fst A.X (DA).X))
      (congrArg₂ (familyPointClass preservation A (poincareFamily A hA)) h₁ h₂)).trans
      ((familyPointClass_poincareFamily_mul_left preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry
          (snd A.X (DA).X)⁻¹ (snd A.X (DA).X) (fst A.X (DA).X)).symm.trans
        ((congrArg (fun u => familyPointClass preservation A (poincareFamily A hA) u
            (fst A.X (DA).X)) (inv_mul_cancel (snd A.X (DA).X))).trans
          (familyPointClass_one_left preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry _)))
  exact LineBundle.isoClass_eq_iff.mp ((LineBundle.isoClass_tensor preservation _ _).trans
    ((congrArg (· * isoClass preservation (𝒫)) hcl).trans key))

include stability in
private lemma familyPointClass_one_right {Z : Over S} (z : Z ⟶ dualScheme A hA) :
    familyPointClass preservation A (poincareFamily A hA) z (1 : Z ⟶ A.X) = 1 := by
  have h := familyPointClass_poincareFamily_mul_right preservation A hA stability z
    (1 : Z ⟶ A.X) 1
  rw [mul_one] at h
  exact left_eq_mul.mp h

/-- Pulling back the Poincaré bundle on the product by the inversion of the
first factor gives its inverse. -/
theorem nonempty_firstFactorInversion_tensor_iso :
    Nonempty (LineBundle.tensor preservation ((LineBundle.pullback (σA).left).obj (𝒫)) (𝒫) ≅
      LineBundle.trivial _) := by
  have hcl : isoClass preservation ((LineBundle.pullback (σA).left).obj (𝒫)) =
      familyPointClass preservation A (poincareFamily A hA) (σA ≫ snd A.X (DA).X)
        (σA ≫ fst A.X (DA).X) := by
    rw [familyPointClass_comp preservation A (poincareFamily A hA) (σA) (snd A.X (DA).X)
      (fst A.X (DA).X)]
    exact (LineBundle.pullbackHom_isoClass (preservation := preservation) (σA).left (𝒫)).symm
  have h₁ : σA ≫ snd A.X (DA).X = snd A.X (DA).X := lift_snd _ _
  have h₂ : σA ≫ fst A.X (DA).X = (fst A.X (DA).X)⁻¹ := lift_fst _ _
  have key : familyPointClass preservation A (poincareFamily A hA) (σA ≫ snd A.X (DA).X)
      (σA ≫ fst A.X (DA).X) * familyPointClass preservation A (poincareFamily A hA)
        (snd A.X (DA).X) (fst A.X (DA).X) = 1 :=
    (congrArg (· * familyPointClass preservation A (poincareFamily A hA) (snd A.X (DA).X)
        (fst A.X (DA).X))
      (congrArg₂ (familyPointClass preservation A (poincareFamily A hA)) h₁ h₂)).trans
      ((familyPointClass_poincareFamily_mul_right preservation A hA stability
          (snd A.X (DA).X) (fst A.X (DA).X)⁻¹ (fst A.X (DA).X)).symm.trans
        ((congrArg (fun x => familyPointClass preservation A (poincareFamily A hA)
            (snd A.X (DA).X) x) (inv_mul_cancel (fst A.X (DA).X))).trans
          (familyPointClass_one_right preservation A hA stability _)))
  exact LineBundle.isoClass_eq_iff.mp ((LineBundle.isoClass_tensor preservation _ _).trans
    ((congrArg (· * isoClass preservation (𝒫)) hcl).trans key))

end Langlands.AbelianScheme
