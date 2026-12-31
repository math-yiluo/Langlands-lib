import Langlands.Ngo.Hitchin.RigidifiedCurveChange
import Langlands.Ngo.Hitchin.RigidifiedTestTransport

/-! # Comparing marked tests by cartesian pasting -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000

namespace RigidifiedCurveChange
variable {B₀ B : Scheme.{u}} {X₀ A₀ : Over B₀} {X A : Over B}
  {C₀ : Over X₀.left} {C : Over X.left} {a₀ : Parameter X₀ C₀ A₀}
  {a : Parameter X C A} {p : C.left ⟶ C₀.left} {q : X.left ⟶ X₀.left}
  {s : A.left ⟶ A₀.left} {t : (family X A).left ⟶ (family X₀ A₀).left}
  (h : ComparesParameters a₀ a p s t) (hp : p ≫ C₀.hom = C.hom ≫ q)
  {Q : Scheme.{u}} (i : Q ⟶ A.left)

local notation "U" => Functor.obj (Over.map A.hom) (Over.mk i)
local notation "V" => Functor.obj (Over.map A₀.hom) (Over.mk (i ≫ s))
local notation "c" => testParameter X a (Over.mk i)
local notation "d" => testParameter X₀ a₀ (Over.mk (i ≫ s))
local notation "L" => parameterTests X c
local notation "F" => (L) ⋙ Over.map p
local notation "G" => parameterTests X₀ d

include h in
private theorem components (T : Over Q) :
    ∃ e : (F).obj T ≅ (G).obj T, e.hom.left ≫ projection X₀ ((Over.map (V).hom).obj T) =
      projection X ((Over.map (U).hom).obj T) := by
  let f := testProjection A (Over.mk i)
  let g := testProjection A₀ (Over.mk (i ≫ s))
  let l := testProjection U T
  let r := testProjection V T
  have outer := (family_isPullback X l).paste_horiz
    ((family_isPullback X f).paste_horiz h.cartesian)
  have right := (family_isPullback X₀ r).paste_horiz (family_isPullback X₀ g)
  let e := outer.isoIsPullback _ _ right
  have he : e.hom ≫ ((Over.pullback X₀.hom).map r).left ≫ ((Over.pullback X₀.hom).map g).left =
      ((Over.pullback X.hom).map l).left ≫ ((Over.pullback X.hom).map f).left ≫ t :=
    outer.isoIsPullback_hom_fst _ _ right
  refine ⟨Over.isoMk e ?_, outer.isoIsPullback_hom_snd _ _ right⟩
  change e.hom ≫ ((Over.pullback X₀.hom).map r).left ≫ ((Over.pullback X₀.hom).map g).left ≫
      a₀.left = (((Over.pullback X.hom).map l).left ≫ ((Over.pullback X.hom).map f).left ≫ a.left) ≫ p
  rw [← Category.assoc _ _ a₀.left, ← Category.assoc e.hom, he]
  simp only [Category.assoc, h.parameter_eq]

private def cmp (T : Over Q) := (components h i T).choose

private theorem cmp_proj (T : Over Q) :
    (cmp h i T).hom.left ≫ projection X₀ ((Over.map (V).hom).obj T) =
      projection X ((Over.map (U).hom).obj T) := (components h i T).choose_spec

include hp in
private theorem cmp_curve (T : Over Q) :
    (cmp h i T).hom.left ≫ (family X₀ ((Over.map (V).hom).obj T)).hom =
      (family X ((Over.map (U).hom).obj T)).hom ≫ q := by
  have w : (cmp h i T).hom.left ≫ (testParameter X₀ d T).left =
      (testParameter X c T).left ≫ p := Over.w (cmp h i T).hom
  rw [← Over.w (testParameter X₀ d T), ← Category.assoc, w, Category.assoc, hp,
    ← Category.assoc, Over.w]

private def iso : (F) ≅ (G) :=
  NatIso.ofComponents (cmp h i) (by
    intro T R f
    apply Over.OverMorphism.ext
    apply (IsPullback.of_hasPullback ((Over.map (V).hom).obj R).hom X₀.hom).hom_ext
    · rw [Over.comp_left, Over.comp_left, Category.assoc ((F).map f).left,
        Category.assoc (cmp h i T).hom.left]
      change ((Over.pullback X.hom).map ((Over.map (U).hom).map f)).left ≫
          (cmp h i R).hom.left ≫ projection X₀ ((Over.map (V).hom).obj R) =
        (cmp h i T).hom.left ≫ ((Over.pullback X₀.hom).map ((Over.map (V).hom).map f)).left ≫
          projection X₀ ((Over.map (V).hom).obj R)
      rw [cmp_proj, (family_isPullback X₀ _).w, ← Category.assoc (cmp h i T).hom.left,
        cmp_proj]
      exact (family_isPullback X ((Over.map (U).hom).map f)).w
    · change (((F).map f ≫ (cmp h i R).hom).left) ≫ (family X₀ ((Over.map (V).hom).obj R)).hom =
        ((cmp h i T).hom ≫ (G).map f).left ≫ (family X₀ ((Over.map (V).hom).obj R)).hom
      rw [← Over.w (testParameter X₀ d R), ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ C₀.hom)
        ((Over.w ((F).map f ≫ (cmp h i R).hom)).trans
          (Over.w ((cmp h i T).hom ≫ (G).map f)).symm))

variable (J₀ : CommGroupScheme C₀.left)
  (x : (Over.map A.hom).obj (Over.mk i) ⟶ X)
  (y : (Over.map A₀.hom).obj (Over.mk (i ≫ s)) ⟶ X₀) (hy : y.left = x.left ≫ q)
local notation "D" => markedParameterTests X₀ J₀ d y
local notation "E" => markedParameterTests X (Functor.obj (CommGroupScheme.baseChange p) J₀) c x

include hp hy in
private theorem cmp_mark (T : Over Q) : (E).m T ≫ (cmp h i T).hom.left = (D).m T := by
  change (𝟙 _ ≫ mark X (testProjection U T ≫ x)) ≫ (cmp h i T).hom.left =
    𝟙 _ ≫ mark X₀ (testProjection V T ≫ y)
  rw [Category.id_comp, Category.id_comp]
  apply (IsPullback.of_hasPullback ((Over.map (V).hom).obj T).hom X₀.hom).hom_ext
  · rw [Category.assoc, cmp_proj, mark_projection, mark_projection]
    rfl
  · change _ ≫ (family X₀ ((Over.map (V).hom).obj T)).hom =
      _ ≫ (family X₀ ((Over.map (V).hom).obj T)).hom
    rw [Category.assoc, cmp_curve h hp i, ← Category.assoc]
    change (mark X (testProjection U T ≫ x) ≫ pullback.snd _ _) ≫ q =
      mark X₀ (testProjection V T ≫ y) ≫ pullback.snd _ _
    simp only [mark, pullback.lift_snd, Over.comp_left, hy, Category.assoc, testProjection,
      Over.homMk_left]

include hp hy in
private theorem factor_eq : (D).factor (Over.mk p) L (iso h i).symm = E := by
  have hm : (fun T => (D).m T ≫ (cmp h i T).inv.left) = (E).m := by
    funext T
    rw [← cmp_mark h hp i J₀ x y hy T, Category.assoc, ← Over.comp_left, Iso.hom_inv_id,
      Over.id_left]
    exact Category.comp_id ((E).m T)
  unfold MarkedTests.factor markedParameterTests
  congr 1

include h hp hy in
private theorem descend [IsAffineHom J₀.X.hom]
    (R : RigidifiedRepresentation X ((CommGroupScheme.baseChange p).obj J₀) c x) :
    ∃ R₀ : RigidifiedRepresentation X₀ J₀ d y, R₀.group = R.group := by
  let Y := Over.mk p
  let e := (iso h i).symm
  have M : Nonempty (((D).factor Y L e).GroupModel R.group) := by
    unfold Y e
    rw [factor_eq h hp i J₀ x y hy]
    exact ⟨MarkedTests.GroupModel.ofRepresentation R⟩
  let N := MarkedTests.GroupModel.transfer ((D).factorComparison Y L e) M.some
    ((D).factor_multiplicative Y L e)
    (fun T => ((CommGroupScheme.baseChange ((L).obj T).hom).obj
      ((CommGroupScheme.baseChange p).obj J₀)).comm)
    (fun T => MorphismProperty.pullback_snd (P := @IsAffineHom) _ ((G).obj T).hom
      ‹IsAffineHom J₀.X.hom›)
  exact ⟨N.representation R.smooth, rfl⟩

end RigidifiedCurveChange

theorem rigidifiedCurveChange : RigidifiedCurveChangeStatement.{u} := by
  intro B₀ B X₀ A₀ X A C₀ C a₀ a p q s t h hp J₀ _ Q i x y hy E
  exact RigidifiedCurveChange.descend h hp i J₀ x y hy E

end Langlands.Ngo.Hitchin
