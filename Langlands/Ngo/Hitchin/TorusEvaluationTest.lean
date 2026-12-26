import Langlands.Ngo.Hitchin.TorusEvaluation

/-! # Restricting a cameral torus evaluation to a test parameter -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.TorusEvaluation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B : Scheme.{u}} {X A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left} {M : Type u} [AddCommGroup M]
  {a : Parameter X C A} (e : TorusEvaluation X π P J M a) (R : Over A.left)

local notation "a₁" => testParameter X a R
local notation "d" => Over.Hom.left (CategoryTheory.Functor.map (Over.pullback X.hom) (testProjection A R))
local notation "D" => Over.map d
local notation "J₁" => centralizer X J a₁
local notation "J₀" => centralizer X J a

variable (a) (V : Over (family X ((Over.map A.hom).obj R)).left)

/-- The two views of the same test over the coefficient space. -/
private def rearrange {Y Z S : Scheme.{u}} (f : Y ⟶ Z) (m : Z ⟶ S) (L : Over Y) :
    (Over.map m).obj ((Over.map f).obj L) ⟶ (Over.map (f ≫ m)).obj L :=
  Over.homMk (𝟙 L.left) ((Category.id_comp (L.hom ≫ f ≫ m)).trans
    (Category.assoc L.hom f m).symm)

private abbrev reassociate := rearrange d a.left V

private def testPoint : (V ⟶ (J₁).X) →* ((D).obj V ⟶ (J₀).X) :=
  let f := reassociate a R V
  let l : ((Over.map (a₁).left).obj V ⟶ J.X) →* ((Over.map a.left).obj ((D).obj V) ⟶ J.X) :=
    { toFun := fun g => f ≫ g
      map_one' := MonObj.comp_one f
      map_mul' := MonObj.comp_mul f }
  (baseChangePointsEquiv a.left J.toGrp ((D).obj V)).symm.toMonoidHom.comp
    (l.comp (baseChangePointsEquiv (a₁).left J.toGrp V).toMonoidHom)

variable {V} {W : Over (family X ((Over.map A.hom).obj R)).left}

private lemma testPoint_eq (s : V ⟶ (J₁).X) :
    baseChangePointsEquiv a.left J.toGrp ((D).obj V) (testPoint (J := J) a R V s) =
      reassociate a R V ≫ baseChangePointsEquiv (a₁).left J.toGrp V s :=
  (baseChangePointsEquiv a.left J.toGrp ((D).obj V)).apply_symm_apply _

private lemma testPoint_comp (f : W ⟶ V) (s : V ⟶ (J₁).X) :
    testPoint (J := J) a R W (f ≫ s) = (D).map f ≫ testPoint (J := J) a R V s := by
  apply (baseChangePointsEquiv a.left J.toGrp ((D).obj W)).injective
  rw [testPoint_eq, GroupScheme.baseChangePointsEquiv_naturality,
    GroupScheme.baseChangePointsEquiv_naturality, testPoint_eq]
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ f.left ≫ _ = f.left ≫ 𝟙 _ ≫ _
  rw [Category.id_comp, Category.id_comp]

variable {a}

/-- Use the evaluation at the original parameter on every test of the
specialized parameter, keeping the two frames on the same scheme. -/
def onTestParameter : TorusEvaluation X π P J M a₁ where
  ev {V} F := (e.ev (F.restrict (reassociate a R V))).comp (testPoint (J := J) a R V)
  natural {V W} F f s χ := by
    change e.ev ((F.restrict ((Over.map (a₁).left).map f)).restrict (reassociate a R W))
      (testPoint (J := J) a R W (f ≫ s)) (Multiplicative.ofAdd χ) = _
    rw [testPoint_comp]
    have h : (F.restrict ((Over.map (a₁).left).map f)).restrict (reassociate a R W) =
        (F.restrict (reassociate a R V)).restrict ((Over.map a.left).map ((D).map f)) := by
      simp [RegularTorusFrame.restrict, reassociate, rearrange]
    rw [h]
    exact e.natural _ ((D).map f) _ χ

/-- Agreement with the regular torus chart survives every change of test. -/
theorem onTestParameter_extends {H : RegularTorusChart rs π P J M} (he : e.Extends H) :
    (e.onTestParameter R).Extends H := by
  intro V F s
  change e.ev (F.restrict (reassociate a R V)).widen (testPoint (J := J) a R V s) = _
  rw [he]
  change H.ev (F.restrict (reassociate a R V))
    (baseChangePointsEquiv a.left J.toGrp ((D).obj V) (testPoint (J := J) a R V s)) =
      H.ev F (baseChangePointsEquiv (a₁).left J.toGrp V s)
  rw [testPoint_eq]
  apply MonoidHom.ext
  intro m
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective m
  rw [H.natural]
  apply Units.ext
  change (𝟙 V.left : V.left ⟶ V.left).appTop _ = _
  rw [Scheme.Hom.id_appTop]
  rfl

end Langlands.Ngo.Hitchin.TorusEvaluation
