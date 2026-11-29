import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoClassGroup
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof

/-! # The symmetric translation class as a function of a parameter -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.GroupScheme.SymmetricTranslationFamily

local notation "Pic" => LineBundle.IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso

variable {S : Scheme.{u}} (G : GroupScheme S) {X A : Over S}

/-- The product of the test scheme with the translation-parameter scheme, over the base. -/
abbrev space (X A : Over S) : Over S :=
  Over.mk (pullback.fst X.hom A.hom ≫ X.hom)

def first (X A : Over S) : space X A ⟶ X :=
  Over.homMk (pullback.fst X.hom A.hom) rfl

def parameter (X A : Over S) : space X A ⟶ A :=
  Over.homMk (pullback.snd X.hom A.hom) pullback.condition.symm

/-- Evaluation at an actual base section of the parameter scheme. -/
def atSection (X A : Over S) (a : Over.mk (𝟙 S) ⟶ A) : X ⟶ space X A :=
  Over.homMk (pullback.lift (𝟙 _) (X.hom ≫ a.left)
    (by
      rw [Category.assoc, Over.w a]
      change 𝟙 _ ≫ X.hom = X.hom ≫ 𝟙 S
      simp)) (by simp [space])

@[reassoc (attr := simp)]
theorem atSection_first (a : Over.mk (𝟙 S) ⟶ A) : atSection X A a ≫ first X A = 𝟙 X := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst ..

@[reassoc]
theorem atSection_parameter (a : Over.mk (𝟙 S) ⟶ A) :
    atSection X A a ≫ parameter X A = toUnit X ≫ a := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd ..

variable (v : X ⟶ G.X) (i : A ⟶ G.X) (c : Pic G.X.left)

/-- The ratio between the two inverse translations and the square of the original
class on the test scheme times the parameter scheme. -/
def familyClass : Pic (space X A).left :=
  pull (((first X A ≫ v) * (parameter X A ≫ i)).left) c *
    pull (((first X A ≫ v) * (parameter X A ≫ i)⁻¹).left) c /
      (pull (first X A ≫ v).left c) ^ 2

private theorem comp_mulRight (a : Over.mk (𝟙 S) ⟶ G.X) :
    v ≫ (GrpObj.mulRight a).hom = v * (toUnit X ≫ a) := by
  change v ≫ ((𝟙 G.X) * (toUnit G.X ≫ a)) = _
  rw [MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc]

private theorem comp_mulRight_inv (a : Over.mk (𝟙 S) ⟶ G.X) :
    v ≫ (GrpObj.mulRight a).inv = v * (toUnit X ≫ a)⁻¹ := by
  change v ≫ (GrpObj.mulRight a⁻¹).hom = _
  rw [comp_mulRight, GrpObj.comp_inv]

theorem pullback_atSection (a : Over.mk (𝟙 S) ⟶ A) :
    pull (atSection X A a).left (familyClass G v i c) =
      pull (v ≫ (GrpObj.mulRight (a ≫ i)).hom).left c *
        pull (v ≫ (GrpObj.mulRight (a ≫ i)).inv).left c / (pull v.left c) ^ 2 := by
  have h₁ : atSection X A a ≫ first X A ≫ v = v := by simp
  have h₂ : atSection X A a ≫ parameter X A ≫ i = toUnit X ≫ a ≫ i := by
    rw [← Category.assoc, atSection_parameter, Category.assoc]
  have hp : atSection X A a ≫ ((first X A ≫ v) * (parameter X A ≫ i)) =
      v ≫ (GrpObj.mulRight (a ≫ i)).hom := by
    rw [MonObj.comp_mul, h₁, h₂, comp_mulRight]
  have hm : atSection X A a ≫ ((first X A ≫ v) * (parameter X A ≫ i)⁻¹) =
      v ≫ (GrpObj.mulRight (a ≫ i)).inv := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, h₁, h₂, comp_mulRight_inv]
  simp only [familyClass, map_div, map_mul, map_pow, LineBundle.pullbackHom_comp_eq _ _ _
    (congrArg Over.Hom.left hp), LineBundle.pullbackHom_comp_eq _ _ _
    (congrArg Over.Hom.left hm), LineBundle.pullbackHom_comp_eq _ _ _ (congrArg Over.Hom.left h₁)]

theorem pullback_atUnit (e : Over.mk (𝟙 S) ⟶ A) (he : e ≫ i = η[G.X]) :
    pull (atSection X A e).left (familyClass G v i c) = 1 := by
  rw [pullback_atSection, he, GrpObj.mulRight_one, Iso.refl_hom, Iso.refl_inv, Category.comp_id,
    pow_two]
  exact div_self' _

section BaseChange

variable {T : Scheme.{u}} (b : T ⟶ S) {Z : Over T}

/-- Evaluation of a family after a base change, for a map whose parameter
projection is the indicated base point after that base change. -/
theorem pullback_along_baseChange
    (w : (Over.map b).obj Z ⟶ space X A)
    (a : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj A)
    (ha : w.left ≫ (parameter X A).left =
      Z.hom ≫ a.left ≫ pullback.fst A.hom b)
    (v' : Z ⟶ ((baseChange b).obj G).X)
    (hv : v'.left ≫ pullback.fst G.X.hom b = w.left ≫ (first X A ≫ v).left) :
    let c' := pull (pullback.fst G.X.hom b) c
    let a' : Over.mk (𝟙 T) ⟶ ((baseChange b).obj G).X := a ≫ (Over.pullback b).map i
    pull w.left (familyClass G v i c) =
      pull (v' ≫ (GrpObj.mulRight a').hom).left c' *
        pull (v' ≫ (GrpObj.mulRight a').inv).left c' / (pull v'.left c') ^ 2 := by
  let H := (baseChange b).obj G
  let j := pullback.fst G.X.hom b
  let a' : Over.mk (𝟙 T) ⟶ H.X := a ≫ (Over.pullback b).map i
  let E := baseChangePointsEquiv b G Z
  have hv' : E v' = w ≫ first X A ≫ v := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left, Over.comp_left, hv]
  have ha' : E (toUnit Z ≫ a') = w ≫ parameter X A ≫ i := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left]
    change (Z.hom ≫ a.left ≫ ((Over.pullback b).map i).left) ≫ j =
      w.left ≫ (parameter X A).left ≫ i.left
    rw [← Category.assoc w.left (parameter X A).left i.left, ha]
    have hi : ((Over.pullback b).map i).left ≫ j =
        pullback.fst A.hom b ≫ i.left := pullback.lift_fst ..
    simp only [Category.assoc, hi]
  have hp : (v' ≫ (GrpObj.mulRight a').hom).left ≫ j =
      w.left ≫ ((first X A ≫ v) * (parameter X A ≫ i)).left := by
    rw [← baseChangePointsEquiv_left, comp_mulRight, map_mul, hv', ha', ← Over.comp_left,
      MonObj.comp_mul]
  have hm : (v' ≫ (GrpObj.mulRight a').inv).left ≫ j =
      w.left ≫ ((first X A ≫ v) * (parameter X A ≫ i)⁻¹).left := by
    rw [← baseChangePointsEquiv_left, comp_mulRight_inv, map_mul, map_inv, hv', ha',
      ← Over.comp_left, MonObj.comp_mul, GrpObj.comp_inv]
  change _ = pull (v' ≫ (GrpObj.mulRight a').hom).left (pull j c) *
    pull (v' ≫ (GrpObj.mulRight a').inv).left (pull j c) / (pull v'.left (pull j c)) ^ 2
  have hp' := (LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso w.left
    ((first X A ≫ v) * (parameter X A ≫ i)).left c).trans
    (LineBundle.pullbackHom_comp_eq pullbackTensorComparisonIsIso _ _ hp c).symm
  have hm' := (LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso w.left
    ((first X A ≫ v) * (parameter X A ≫ i)⁻¹).left c).trans
    (LineBundle.pullbackHom_comp_eq pullbackTensorComparisonIsIso _ _ hm c).symm
  have h₀ : pull w.left (pull (first X A ≫ v).left c) = pull v'.left (pull j c) :=
    (LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso w.left
      (first X A ≫ v).left c).trans
    (LineBundle.pullbackHom_comp_eq pullbackTensorComparisonIsIso _ _ hv c).symm
  simp only [familyClass, map_div, map_mul, map_pow]
  exact congrArg₂ (fun a d : Pic Z.left ↦ a / d)
    (congrArg₂ (fun a d : Pic Z.left ↦ a * d) hp' hm')
    (congrArg (fun a : Pic Z.left ↦ a ^ (2 : ℕ)) h₀)

end BaseChange

end Langlands.GroupScheme.SymmetricTranslationFamily
