import Langlands.AlgebraicGeometry.Picard.DualSchemeMap
import Langlands.AlgebraicGeometry.Picard.DualBaseChangePoincare
import Langlands.AlgebraicGeometry.Picard.PoincareSquare
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoLemmas

/-! # The Poincaré line bundle at points of `A ×_S A^∨` -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule

variable {S : Scheme.{u}}

/-- The Poincaré line bundle pulled back along the point `(x, y)` of `A ×_S A^∨`
with values in `Z`: the pullback of the chosen Poincaré family on
`A^∨ ×_S A` along `(y, x)`. -/
def poincarePoint (A : AbelianScheme S) (hA : HasDualScheme A) {Z : Scheme.{u}}
    (x : Z ⟶ A.X.left) (y : Z ⟶ (dualScheme A hA).left)
    (h : y ≫ (dualScheme A hA).hom = x ≫ A.X.hom) : LineBundle Z :=
  (LineBundle.pullback (pullback.lift y x h)).obj
    ((RigidifiedLineBundle.forget _).obj (poincareFamily A hA))

/-- Points that are equal give isomorphic Poincaré line bundles. -/
def poincarePointCongr (A : AbelianScheme S) (hA : HasDualScheme A) {Z : Scheme.{u}}
    {x x' : Z ⟶ A.X.left} {y y' : Z ⟶ (dualScheme A hA).left}
    (h : y ≫ (dualScheme A hA).hom = x ≫ A.X.hom)
    (h' : y' ≫ (dualScheme A hA).hom = x' ≫ A.X.hom) (hx : x = x') (hy : y = y') :
    poincarePoint A hA x y h ≅ poincarePoint A hA x' y' h' :=
  LineBundle.pullbackEqIso (by subst hx hy; rfl) _

/-- Pulling back a Poincaré point along a morphism gives the Poincaré point of
the composites. -/
def poincarePointComp (A : AbelianScheme S) (hA : HasDualScheme A) {Z Z' : Scheme.{u}}
    (g : Z' ⟶ Z) (x : Z ⟶ A.X.left) (y : Z ⟶ (dualScheme A hA).left)
    (h : y ≫ (dualScheme A hA).hom = x ≫ A.X.hom) :
    (LineBundle.pullback g).obj (poincarePoint A hA x y h) ≅
      poincarePoint A hA (g ≫ x) (g ≫ y) (by rw [Category.assoc, h, Category.assoc]) :=
  LineBundle.pullbackCompEqIso g _ (by apply pullback.hom_ext <;> simp) _

variable {A B : AbelianScheme S}

/-- For a homomorphism `f : A ⟶ B`, the Poincaré bundle of `B` at `(f x, y)` is
isomorphic to the Poincaré bundle of `A` at `(x, f^∨ y)`, where `f^∨` is the
dual map classifying the pullback of the Poincaré family of `B` along `f`. -/
theorem nonempty_poincarePoint_dualSchemeMap (preservation : HomPicardZeroPullbackStatement.{u})
    (f : A ⟶ B) (hA : HasDualScheme A) (hB : HasDualScheme B) {Z : Scheme.{u}}
    (x : Z ⟶ A.X.left) (y : Z ⟶ (dualScheme B hB).left)
    (h : y ≫ (dualScheme B hB).hom = x ≫ A.X.hom) :
    Nonempty (poincarePoint B hB (x ≫ hom f) y
        (by rw [h, Category.assoc, (groupHom f).hom.hom.w]) ≅
      poincarePoint A hA x (y ≫ (dualSchemeMap preservation f hA hB).left)
        (by rw [Category.assoc, Over.w, h])) := by
  let ρ : Z ⟶ (relativeSpace A.X.hom).obj (dualScheme B hB) := pullback.lift y x h
  have e₁ : pullback.lift y (x ≫ hom f) (by rw [h, Category.assoc, (groupHom f).hom.hom.w]) =
      ρ ≫ (homFamilySpaceMap f).app (dualScheme B hB) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, homFamilySpaceMap_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, homFamilySpaceMap_snd, ← Category.assoc,
        pullback.lift_snd]
  have e₂ : pullback.lift (y ≫ (dualSchemeMap preservation f hA hB).left) x
      (by rw [Category.assoc, Over.w, h]) =
      ρ ≫ (relativeSpace A.X.hom).map (dualSchemeMap preservation f hA hB) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, relativeSpace_map_fst, ← Category.assoc,
        pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, relativeSpace_map_snd, pullback.lift_snd]
  have E : (LineBundle.pullback ((relativeSpace A.X.hom).map
        (dualSchemeMap preservation f hA hB))).obj
        ((RigidifiedLineBundle.forget _).obj (poincareFamily A hA)) ≅
      (LineBundle.pullback ((homFamilySpaceMap f).app (dualScheme B hB))).obj
        ((RigidifiedLineBundle.forget _).obj (poincareFamily B hB)) :=
    (RigidifiedLineBundle.forget _).mapIso (dualSchemeMapPullbackIso preservation f hA hB)
  exact ⟨LineBundle.pullbackEqIso e₁ _ ≪≫ (LineBundle.pullbackCompEqIso ρ _ rfl _).symm ≪≫
    (LineBundle.pullback ρ).mapIso E.symm ≪≫ LineBundle.pullbackCompEqIso ρ _ rfl _ ≪≫
    (LineBundle.pullbackEqIso e₂ _).symm⟩

section BaseChange

variable (universality : PicardZeroUniversalBaseChangeStatement.{u})
  {S' : Scheme.{u}} (b : S' ⟶ S) (A : AbelianScheme S) (hA : HasDualScheme A)
  (hA' : HasDualScheme ((baseChange b).obj A))

private lemma baseChange_point_comm {Z : Scheme.{u}}
    (x : Z ⟶ ((baseChange b).obj A).X.left)
    (y : Z ⟶ ((Over.pullback b).obj (dualScheme A hA)).left)
    (h : y ≫ ((Over.pullback b).obj (dualScheme A hA)).hom = x ≫ ((baseChange b).obj A).X.hom) :
    (y ≫ pullback.fst (dualScheme A hA).hom b) ≫ (dualScheme A hA).hom =
      (x ≫ pullback.fst A.X.hom b) ≫ A.X.hom := by
  have h' : y ≫ pullback.snd (dualScheme A hA).hom b = x ≫ pullback.snd A.X.hom b := h
  rw [Category.assoc, pullback.condition, ← Category.assoc, h', Category.assoc,
    ← pullback.condition, Category.assoc]

/-- The Poincaré bundle of `A` at the images of a point of the base change is
isomorphic to the Poincaré bundle of the base change of `A` at that point,
transported by the canonical comparison of the base-changed dual. -/
theorem nonempty_poincarePoint_baseChange {Z : Scheme.{u}}
    (x : Z ⟶ ((baseChange b).obj A).X.left)
    (y : Z ⟶ ((Over.pullback b).obj (dualScheme A hA)).left)
    (h : y ≫ ((Over.pullback b).obj (dualScheme A hA)).hom = x ≫ ((baseChange b).obj A).X.hom) :
    Nonempty (poincarePoint A hA (x ≫ pullback.fst A.X.hom b)
        (y ≫ pullback.fst (dualScheme A hA).hom b) (baseChange_point_comm b A hA x y h) ≅
      poincarePoint ((baseChange b).obj A) hA' x
        (y ≫ (dualSchemeBaseChangeIso universality b A hA hA').hom.left)
        (by rw [Category.assoc, Over.w, h])) := by
  let ρ : Z ⟶ (relativeSpace ((baseChange b).obj A).X.hom).obj
      ((Over.pullback b).obj (dualScheme A hA)) := pullback.lift y x h
  have e₁ : pullback.lift (y ≫ pullback.fst (dualScheme A hA).hom b) (x ≫ pullback.fst A.X.hom b)
      (baseChange_point_comm b A hA x y h) =
      ρ ≫ baseChangeFamilySpaceMap b A (dualScheme A hA) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, baseChangeFamilySpaceMap_fst, ← Category.assoc,
        pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, baseChangeFamilySpaceMap_snd, ← Category.assoc,
        pullback.lift_snd]
  have e₂ : pullback.lift (y ≫ (dualSchemeBaseChangeIso universality b A hA hA').hom.left) x
      (by rw [Category.assoc, Over.w, h]) =
      ρ ≫ (relativeSpace ((baseChange b).obj A).X.hom).map
        (dualSchemeBaseChangeIso universality b A hA hA').hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, relativeSpace_map_fst, ← Category.assoc,
        pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, relativeSpace_map_snd, pullback.lift_snd]
  have E : (LineBundle.pullback ((relativeSpace ((baseChange b).obj A).X.hom).map
        (dualSchemeBaseChangeIso universality b A hA hA').hom)).obj
        ((RigidifiedLineBundle.forget _).obj (poincareFamily ((baseChange b).obj A) hA')) ≅
      (LineBundle.pullback (baseChangeFamilySpaceMap b A (dualScheme A hA))).obj
        ((RigidifiedLineBundle.forget _).obj (poincareFamily A hA)) :=
    (RigidifiedLineBundle.forget _).mapIso
      (dualSchemeBaseChangePullbackIso universality b A hA hA') ≪≫
      poincareFamilyBaseChangeForgetIso b A hA
  exact ⟨LineBundle.pullbackEqIso e₁ _ ≪≫ (LineBundle.pullbackCompEqIso ρ _ rfl _).symm ≪≫
    (LineBundle.pullback ρ).mapIso E.symm ≪≫ LineBundle.pullbackCompEqIso ρ _ rfl _ ≪≫
    (LineBundle.pullbackEqIso e₂ _).symm⟩

end BaseChange

end Langlands.AbelianScheme
