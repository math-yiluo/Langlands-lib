import Langlands.GroupScheme.SectionTwistPullback
import Langlands.GroupScheme.SectionTorsorTwistMapProof

/-! # Restriction of balanced twists along the parameter space -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Functor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace SectionTorsorTwist

section Group
variable {B : Scheme.{u}} (H : GroupScheme B) {U W : Over B}
    (g : U ⟶ W) {V : Over U.left}

private abbrev project (h : V ⟶ ((baseChange U.hom).obj H).X) :=
  baseChangePointsEquiv g.left ((baseChange W.hom).obj H) V
    (h ≫ (groupComparison H g).inv.hom.hom)

private theorem project_left (h : V ⟶ ((baseChange U.hom).obj H).X) :
    (baseChangePointsEquiv W.hom H ((Over.map g.left).obj V) (project H g h)).left =
      (baseChangePointsEquiv U.hom H V h).left := by
  simp only [project, baseChangePointsEquiv_left, Over.comp_left, Category.assoc]
  exact congrArg (h.left ≫ ·) (Descent.pullbackComparison_inv_fst W.hom g.left U.hom (Over.w g) H)

private theorem project_smul (Q : Fiber H W) (h : V ⟶ ((baseChange U.hom).obj H).X)
    (t : V ⟶ ((reindex H g).obj Q).X) :
    point g.left Q.X V (h • t) = project H g h • point g.left Q.X V t := by
  rw [show h • t = _ from (Q.pullback g.left).changeGroup_smul (groupComparison H g) h t]
  exact Q.pullbackPointsEquiv_smul g.left V _ t

end Group

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
  [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {X Y : Over C.left} (g : X ⟶ Y)
  {Q : Fiber (fibreGroup b ε) Y}
  {A : QuotientObject.Fiber G Z ((Over.map C.hom).obj Y)}

local notation "g₀" => CategoryTheory.Functor.map (Over.map (Over.hom C)) g
local notation "R" => QuotientObject.reindex G Z g₀
local notation "J" => fibreGroup b ε
local notation "X₀" => CategoryTheory.Functor.obj (Over.map (Over.hom C)) X
local notation "Y₀" => CategoryTheory.Functor.obj (Over.map (Over.hom C)) Y

private theorem value_project {V : Over X.left} (t : V ⟶ ((R).obj A).P.X) :
    (point (X₀).hom Z V (t ≫ ((R).obj A).a.hom)).left =
      (point (Y₀).hom Z ((Over.map g.left).obj V) (point g.left A.P.X V t ≫ A.a.hom)).left := by
  change (t.left ≫ ((R).obj A).a.hom.left) ≫ pullback.fst Z.hom (X₀).hom =
    ((t.left ≫ projection G g₀ A.P) ≫ A.a.hom.left) ≫ pullback.fst Z.hom (Y₀).hom
  simp only [Category.assoc]
  exact congrArg (t.left ≫ ·) (QuotientObject.restrict_fst G Z g₀ A)

theorem restrict_parameter (ha : OverParameter χ (𝟙 Z) (basePoint Y) A) :
    OverParameter χ (𝟙 Z) (basePoint X) ((R).obj A) := by
  unfold OverParameter
  rw [Category.id_comp, ← Category.id_comp ((R).obj A).a.hom]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, value_project g (A := A)]
  have h := BalancedAction.parameter ha
    (point g.left A.P.X ((R).obj A).P.X (𝟙 ((R).obj A).P.X))
  refine (congrArg (fun a => a.left) h).trans ?_
  change (((R).obj A).P.X.hom ≫ g.left) ≫ Y.hom = ((R).obj A).P.X.hom ≫ X.hom
  rw [Category.assoc, g.w]

private theorem operator_project {V : Over X.left} (t : V ⟶ ((R).obj A).P.X)
    (h : V ⟶ ((baseChange X.hom).obj J).X)
    (hx : point (X₀).hom Z V (t ≫ ((R).obj A).a.hom) ≫ χ =
      basePoint (Z := X₀) V ≫ basePoint X)
    (hy : point (Y₀).hom Z ((Over.map g.left).obj V) (point g.left A.P.X V t ≫ A.a.hom) ≫ χ =
      basePoint (Z := Y₀) ((Over.map g.left).obj V) ≫ basePoint Y) :
    project G g₀ (sectionOperator b χ ε f (basePoint X)
      (point (X₀).hom Z V (t ≫ ((R).obj A).a.hom)) hx h) =
      sectionOperator b χ ε f (basePoint Y)
        (point (Y₀).hom Z ((Over.map g.left).obj V) (point g.left A.P.X V t ≫ A.a.hom))
        hy (project J g h) := by
  apply (baseChangePointsEquiv (Y₀).hom G ((Over.map g.left).obj V)).injective
  apply Over.OverMorphism.ext
  refine (project_left G g₀ (V := V) (sectionOperator b χ ε f (basePoint X)
    (point (X₀).hom Z V (t ≫ ((R).obj A).a.hom)) hx h)).trans ?_
  unfold sectionOperator
  simp only [MulEquiv.apply_symm_apply]
  unfold sectionValue stabilizerValue
  simp only [Over.homMk_left]
  apply congrArg (· ≫ (stabGroup b).left)
  apply congrArg (· ≫ f.hom.hom.left)
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullback.lift_fst]
    exact (project_left J g h).symm
  · rw [pullback.lift_snd, pullback.lift_snd]
    exact value_project g (A := A) t

private theorem restrict_equivariant (D : SectionTorsorTwist χ ε f (basePoint Y) Q A)
    {V : Over X.left} (k : V ⟶ ((baseChange (X₀).hom).obj G).X)
    (r : V ⟶ ((reindex J g).obj Q).X) (t : V ⟶ ((R).obj A).P.X) :
    lift r (k • t) ≫ binary g.left D.q =
      k • (show V ⟶ ((R).obj D.B).P.X from lift r t ≫ binary g.left D.q) := by
  apply (point g.left D.B.P.X V).injective
  refine (point_binary g.left D.q r (k • t)).trans ?_
  refine Eq.trans ?_ (project_smul G g₀ D.B.P k (lift r t ≫ binary g.left D.q)).symm
  refine Eq.trans ?_ (congrArg (fun y : (Over.map (g₀).left).obj V ⟶ D.B.P.X =>
    project G g₀ k • y) (point_binary g.left D.q r t).symm)
  refine Eq.trans ?_ (D.equivariant (project G g₀ k) (point g.left Q.X V r)
    (point g.left A.P.X V t))
  exact congrArg (fun y => lift (point g.left Q.X V r) y ≫ D.q) (project_smul G g₀ A.P k t)

private theorem restrict_balanced (D : SectionTorsorTwist χ ε f (basePoint Y) Q A)
    (ha : OverParameter χ (𝟙 Z) (basePoint Y) A) {V : Over X.left}
    (h : V ⟶ ((baseChange X.hom).obj J).X)
    (r : V ⟶ ((reindex J g).obj Q).X) (t : V ⟶ ((R).obj A).P.X)
    (hx : point (X₀).hom Z V (t ≫ ((R).obj A).a.hom) ≫ χ =
      basePoint (Z := X₀) V ≫ basePoint X) :
    lift (h • r) t ≫ binary g.left D.q =
      lift r (sectionOperator b χ ε f (basePoint X)
        (point (X₀).hom Z V (t ≫ ((R).obj A).a.hom)) hx h • t) ≫ binary g.left D.q := by
  let k := sectionOperator b χ ε f (basePoint X)
    (point (X₀).hom Z V (t ≫ ((R).obj A).a.hom)) hx h
  have hy := BalancedAction.parameter ha (point g.left A.P.X V t)
  apply (point g.left D.B.P.X V).injective
  refine (point_binary g.left D.q (h • r) t).trans ?_
  refine Eq.trans ?_ (point_binary g.left D.q r (k • t)).symm
  refine (congrArg (fun y => lift y (point g.left A.P.X V t) ≫ D.q)
    (project_smul J g Q h r)).trans ?_
  refine (D.balanced (project J g h) (point g.left Q.X V r) (point g.left A.P.X V t) hy).trans ?_
  apply congrArg (fun y => lift (point g.left Q.X V r) y ≫ D.q)
  symm
  refine (project_smul G g₀ A.P k t).trans ?_
  exact congrArg (· • point (g₀).left A.P.X V t) (operator_project (f := f) (A := A) g t h hx hy)

/-- Pull the entire balanced product presentation back to a new test scheme. -/
def restrict (D : SectionTorsorTwist χ ε f (basePoint Y) Q A)
    (ha : OverParameter χ (𝟙 Z) (basePoint Y) A) :
    SectionTorsorTwist χ ε f (basePoint X) ((reindex J g).obj Q) ((R).obj A) where
  B := (R).obj D.B
  parameter := restrict_parameter g D.parameter
  q := binary g.left D.q
  isIso_pair := TwistBaseChange.isIso_pair g.left D.q D.isIso_pair
  balanced := restrict_balanced g D ha
  equivariant := restrict_equivariant g D
  descend := by
    let F := Over.pullback g.left
    let a := (QuotientObject.targetComparison Z (Y₀).hom g.left (X₀).hom (Over.w g₀)).hom
    change (LaxMonoidal.μ F Q.X A.P.X ≫ F.map D.q) ≫ F.map D.B.a.hom ≫ a =
      snd (F.obj Q.X) (F.obj A.P.X) ≫ F.map A.a.hom ≫ a
    rw [Category.assoc, ← Category.assoc (F.map D.q), ← F.map_comp, D.descend,
      F.map_comp, Category.assoc, Monoidal.μ_snd_assoc]

end SectionTorsorTwist

private theorem compare_twists {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z} [IsCommMonObj (fibreGroup b ε).X]
    {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    (hf : IsEquivariantExtension b χ ε f) {c : T ⟶ C}
    {Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
    {A : QuotientObject.Fiber G Z T} (ha : OverParameter χ (𝟙 Z) c A)
    (E D : SectionTorsorTwist χ ε f c Q A) :
    ∃! w : E.B ⟶ D.B, E.q ≫ w.e.iso.hom = D.q := by
  refine (existsUnique_congr ?_).mpr
    (sectionTorsorTwistMap χ ε f hf c ha ha E D (𝟙 Q) (𝟙 A))
  intro w
  constructor
  · intro hw V r t
    change lift r t ≫ E.q ≫ w.e.iso.hom = lift (r ≫ 𝟙 _) (t ≫ 𝟙 _) ≫ D.q
    rw [hw, Category.comp_id, Category.comp_id]
  · intro hw
    have h := hw (fst Q.X A.P.X) (snd Q.X A.P.X)
    change lift (fst _ _) (snd _ _) ≫ E.q ≫ w.e.iso.hom =
      lift (fst _ _ ≫ 𝟙 _) (snd _ _ ≫ 𝟙 _) ≫ D.q at h
    simpa only [Category.comp_id, lift_fst_snd, Category.id_comp] using h

theorem sectionTwistPullback : SectionTwistPullbackStatement.{u} := by
  intro S G Z C b χ ε _ f hf X Y g A ha
  have h := SectionTorsorTwist.restrict_parameter g ha
  refine ⟨h, ?_⟩
  intro Q D E
  exact compare_twists hf h E (D.restrict g ha)

end Langlands.GroupScheme.ActionStabilizer
