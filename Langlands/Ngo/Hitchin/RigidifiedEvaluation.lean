import Langlands.Ngo.Hitchin.FramedDifference
import Langlands.Ngo.Hitchin.RigidifiedRepresentation

/-! # Evaluation of the centralizer on marked test curves -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace FramedTorsor

variable {S : Scheme.{u}} (H : GroupScheme S) (U : Over S) (Z : Over U.left)

/-- Sections of the pullback group as points of the original group. -/
def sectionsEquiv :
    (Over.mk (𝟙 U.left) ⟶ ((GroupScheme.baseChange U.hom).obj H).X) ≃ (U ⟶ H.X) where
  toFun s := Over.homMk (s.left ≫ pullback.fst H.X.hom U.hom) (by
    have h : s.left ≫ pullback.snd H.X.hom U.hom = 𝟙 _ := Over.w s
    rw [Category.assoc, pullback.condition, ← Category.assoc, h]
    exact Category.id_comp U.hom)
  invFun s := Over.homMk (pullback.lift s.left (𝟙 U.left)
    ((Over.w s).trans (Category.id_comp U.hom).symm)) (pullback.lift_snd _ _ _)
  left_inv s := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w s).symm
  right_inv s := Over.OverMorphism.ext (pullback.lift_fst _ _ _)

local notation "H₀" => Functor.obj (GroupScheme.baseChange U.hom) H

lemma evaluate_sections (s : Over.mk (𝟙 U.left) ⟶ (H₀).X) :
    baseChangePointsEquiv U.hom H Z (evaluate H₀ Z s) =
      testProjection U Z ≫ sectionsEquiv H U s :=
  Over.OverMorphism.ext (Category.assoc Z.hom s.left (pullback.fst H.X.hom U.hom))

theorem evaluate_injective_iff :
    Function.Injective (evaluate H₀ Z) ↔
      Function.Injective (fun σ : U ⟶ H.X => testProjection U Z ≫ σ) := by
  constructor
  · intro h x y
    obtain ⟨a, rfl⟩ := (sectionsEquiv H U).surjective x
    obtain ⟨b, rfl⟩ := (sectionsEquiv H U).surjective y
    intro e
    have eq := (evaluate_sections H U Z a).trans (e.trans (evaluate_sections H U Z b).symm)
    exact congrArg (sectionsEquiv H U) (h ((baseChangePointsEquiv U.hom H Z).injective eq))
  · intro h a b e
    apply (sectionsEquiv H U).injective
    apply h
    exact (evaluate_sections H U Z a).symm.trans
      ((congrArg (baseChangePointsEquiv U.hom H Z) e).trans (evaluate_sections H U Z b))

end FramedTorsor

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)

/-- Restriction of a centralizer section to the marked test scheme. -/
def markedEvaluation (T : Over A.left) :=
  fun s : (parameterTests X a).obj T ⟶ J.X =>
    testProjection ((parameterTests X a).obj T) (markedTest X (testProjection A T ≫ x)) ≫ s

theorem rigidified_thin_iff [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
    (T : Over A.left) :
    (∀ R S : rigidifiedFiber X J a x T, Subsingleton (R ⟶ S)) ↔
      Function.Injective (markedEvaluation X J a x T) := by
  let U := (parameterTests X a).obj T
  let Z := markedTest X (testProjection A T ≫ x)
  let H := (GroupScheme.baseChange U.hom).obj J.toGrp
  have : Flat H.X.hom := inferInstanceAs (Flat (pullback.snd J.X.hom U.hom))
  have : LocallyOfFinitePresentation H.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom U.hom))
  exact (FramedTorsor.thin_iff (H := H) (Z := Z)).trans
    (FramedTorsor.evaluate_injective_iff J.toGrp U Z)

/-- Injectivity at the mark supplies uniqueness of arrows for a smooth
multiplicative representation of the classes of framed torsors. -/
def RigidifiedRepresentation.ofEvaluation
    (he : ∀ T, Function.Injective (markedEvaluation X J a x T))
    (P : CommGroupScheme A.left) (hP : Smooth P.X.hom)
    (e : rigidifiedClasses X J a x ≅ (schemeYoneda A.left).obj P.X)
    (hm : ∀ (T : Over A.left) (R S : rigidifiedFiber X J a x T),
      ∃ D : FppfTorsor.ContractedProduct R.torsor S.torsor,
        rigidifiedValue X J a x (P := P) e (R.product S D) =
          rigidifiedValue X J a x (P := P) e R * rigidifiedValue X J a x (P := P) e S) :
    RigidifiedRepresentation X J a x where
  group := P
  smooth := hP
  represents := e
  thin T := FramedTorsor.subsingleton_of_injective
    ((FramedTorsor.evaluate_injective_iff J.toGrp ((parameterTests X a).obj T)
      (markedTest X (testProjection A T ≫ x))).mpr (he T))
  product := hm

end Langlands.Ngo.Hitchin
