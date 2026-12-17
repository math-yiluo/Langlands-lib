import Langlands.GroupScheme.SectionScaling
import Langlands.GroupScheme.SectionExtensionEquivarianceProof

/-! # Points of the total space of the section group -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer.Scaling

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G : GroupScheme S} {C Z T V : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    {U : Z.left.Opens} {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

abbrev total (b : SchemeAction G Z) (ε : C ⟶ Z) :=
  (Over.map C.hom).obj (fibreGroup b ε).X

abbrev param (j : T ⟶ total b ε) := j ≫ basePoint (fibreGroup b ε).X

private def toI (j : T ⟶ total b ε) : T ⟶ stab b :=
  Over.homMk (j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left) (by
    rw [← (stabProj b).w, ← Category.assoc]
    refine Eq.trans ?_ (param j ≫ ε).w
    apply congrArg (· ≫ Z.hom)
    change (j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left) ≫
      (stabilizerGroup b).X.hom = (j.left ≫ pullback.snd (stabilizerGroup b).X.hom ε.left) ≫ ε.left
    rw [Category.assoc, pullback.condition, Category.assoc])

private theorem toI_proj (j : T ⟶ total b ε) :
    toI j ≫ stabProj b = param j ≫ ε := by
  apply Over.OverMorphism.ext
  change (j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left) ≫
    (stabilizerGroup b).X.hom = (j.left ≫ pullback.snd (stabilizerGroup b).X.hom ε.left) ≫ ε.left
  rw [Category.assoc, pullback.condition, Category.assoc]

def incl (j : T ⟶ total b ε) : T ⟶ G.X := toI j ≫ stabGroup b

theorem incl_left (j : T ⟶ total b ε) :
    (incl j).left =
      j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left :=
  Category.assoc _ _ _

theorem incl_comp (p : V ⟶ T) (j : T ⟶ total b ε) :
    incl (p ≫ j) = p ≫ incl j := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, incl_left, Category.assoc]

theorem ext {j k : T ⟶ total b ε} (hp : param j = param k) (hi : incl j = incl k) :
    j = k := by
  have he : toI j = toI k := by
    apply stab_hom_ext b hi
    rw [toI_proj, toI_proj, hp]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg Over.Hom.left he
  · exact congrArg Over.Hom.left hp

def pack (ε : C ⟶ Z) (c : T ⟶ C) (g : T ⟶ G.X) (hg : b.act g (c ≫ ε) = c ≫ ε) :
    T ⟶ total b ε :=
  totalPoint (J := fibreGroup b ε) c (Over.homMk
    (pullback.lift (stabLift b g (c ≫ ε) hg).left c.left
      (congrArg Over.Hom.left (stabLift_stabProj b g (c ≫ ε) hg))) (pullback.lift_snd _ _ _))

theorem pack_param (c : T ⟶ C) (g : T ⟶ G.X) (hg : b.act g (c ≫ ε) = c ≫ ε) :
    param (pack ε c g hg) = c :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem pack_incl (c : T ⟶ C) (g : T ⟶ G.X) (hg : b.act g (c ≫ ε) = c ≫ ε) :
    incl (pack ε c g hg) = g := by
  apply Over.OverMorphism.ext
  rw [incl_left]
  unfold pack totalPoint
  simp only [Over.homMk_left, pullback.lift_fst_assoc]
  exact congrArg Over.Hom.left (stabLift_stabGroup b g (c ≫ ε) hg)

def eval (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (j : T ⟶ total b ε) (x : T ⟶ Z) (hx : param j = x ≫ χ) :=
  sectionValue b χ ε f x j.left (congrArg Over.Hom.left hx)

theorem eval_naturality (p : V ⟶ T) (j : T ⟶ total b ε) (x : T ⟶ Z) (hx : param j = x ≫ χ)
    (j' : V ⟶ total b ε) (x' : V ⟶ Z) (hx' : param j' = x' ≫ χ)
    (hj : p ≫ j = j') (he : p ≫ x = x') :
    p ≫ eval f j x hx = eval f j' x' hx' :=
  sectionValue_naturality p _ _ _ _ _ _ he (congrArg Over.Hom.left hj)

theorem eval_fixed (j : T ⟶ total b ε) (x : T ⟶ Z) (hx : param j = x ≫ χ) :
    b.act (eval f j x hx) x = x := by
  let u := pullback.lift j.left x.left (show j.left ≫ (fibreGroup b ε).X.hom =
    x.left ≫ χ.left from congrArg Over.Hom.left hx)
  have h : (u ≫ f.hom.hom.left) ≫ (stabProj b).left = x.left := by
    erw [Category.assoc, f.hom.hom.w]
    exact pullback.lift_snd _ _ _
  let v : T ⟶ stab b := Over.homMk (u ≫ f.hom.hom.left) (by
    rw [← (stabProj b).w, ← Category.assoc, h, x.w])
  have hv : v ≫ stabProj b = x := Over.OverMorphism.ext h
  change b.act (v ≫ stabGroup b) x = x
  simpa only [b.naturality, hv] using congrArg (v ≫ ·) (act_stabGroup_stabProj b)

theorem eval_section (hf : IsSectionExtension b χ ε U f)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U) (hε : ε ≫ χ = 𝟙 C)
    (j : T ⟶ total b ε) (c : T ⟶ C) (hx : param j = (c ≫ ε) ≫ χ) :
    eval f j (c ≫ ε) hx = incl j := by
  apply Over.OverMorphism.ext
  rw [incl_left]
  exact hf.value_at_section hu hε c j.left (congrArg Over.Hom.left hx)

theorem totalPoint_param (c : T ⟶ C) (j : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    param (totalPoint (J := fibreGroup b ε) c j) = c := Over.OverMorphism.ext j.w

variable (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (x : T ⟶ Z) (c : T ⟶ C)

private def inMap (hc : c = x ≫ χ) :
    (Over.map χ.left).obj (Over.mk x.left) ⟶ Over.mk c.left :=
  Over.homMk (𝟙 T.left) (by
    change 𝟙 T.left ≫ c.left = x.left ≫ χ.left
    rw [Category.id_comp]
    exact congrArg Over.Hom.left hc)

private def outMap : T ⟶ (Over.map Z.hom).obj (Over.mk x.left) :=
  Over.homMk (𝟙 T.left) (by rw [Category.id_comp]; exact x.w)

private def input (hc : c = x ≫ χ) (j : Over.mk c.left ⟶ (fibreGroup b ε).X) :=
  (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).symm
    (inMap x c hc ≫ j)

/-- Evaluation on a prescribed fibre is a group homomorphism. -/
def evalHom (hc : c = x ≫ χ) : (Over.mk c.left ⟶ (fibreGroup b ε).X) →* (T ⟶ G.X) where
  toFun j := outMap x ≫ baseChangePointsEquiv Z.hom G (Over.mk x.left)
    (input x c hc j ≫ (f ≫ stabilizerHom b).hom.hom)
  map_one' := by simp only [input, map_one, MonObj.comp_one, MonObj.one_comp]
  map_mul' j k := by simp only [input, map_mul, MonObj.comp_mul, MonObj.mul_comp]

theorem evalHom_apply (hc : c = x ≫ χ) (j : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    evalHom f x c hc j = eval f (totalPoint (J := fibreGroup b ε) c j) x
      ((totalPoint_param c j).trans hc) := by
  have he := (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).apply_symm_apply
    (inMap x c hc ≫ j)
  have h₁ : (input x c hc j).left ≫ pullback.fst (fibreGroup b ε).X.hom χ.left =
      j.left := (congrArg Over.Hom.left he).trans (Category.id_comp _)
  have h₂ : (input x c hc j).left ≫ pullback.snd (fibreGroup b ε).X.hom χ.left =
      x.left := Over.w _
  apply Over.OverMorphism.ext
  change (outMap x ≫ baseChangePointsEquiv Z.hom G (Over.mk x.left)
    (input x c hc j ≫ (f ≫ stabilizerHom b).hom.hom)).left = _
  rw [Grp.comp_hom_hom, Over.comp_left, baseChangePointsEquiv_left, Over.comp_left,
    stabilizerHom_hom]
  simp only [outMap, Over.homMk_left, Over.comp_left, Category.assoc,
    stabIncl_left_fst, eval, sectionValue, stabilizerValue]
  erw [Category.id_comp]
  apply congrArg (· ≫ f.hom.hom.left ≫ (stabGroup b).left)
  apply pullback.hom_ext
  · exact h₁.trans (pullback.lift_fst _ _ _).symm
  · exact h₂.trans (pullback.lift_snd _ _ _).symm

end Langlands.GroupScheme.ActionStabilizer.Scaling
