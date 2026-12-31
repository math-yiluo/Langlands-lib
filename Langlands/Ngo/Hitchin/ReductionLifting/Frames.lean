import Langlands.Ngo.Hitchin.ReductionLifting.Comparison
import Langlands.GroupScheme.CocycleFppfDescent
import Langlands.GroupScheme.TorsorExcisionPoints

/-! # Transitions of frames of relative torsors -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base

namespace Langlands.Ngo.Hitchin.ReductionLifting.Cover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U W Z T : Over S} {J K : GroupScheme S}

lemma free (P : Fiber J W) (x : Z ⟶ total P) {g h : Z ⟶ J.X}
    (he : act P g x = act P h x) : g = h :=
  (transitive P x (act P h x) (act_π P h x).symm).unique he rfl

lemma triangle (P : Fiber J W) {x y z : Z ⟶ total P} {r s t : Z ⟶ J.X}
    (h₁ : act P r y = x) (h₂ : act P s z = y) (h₃ : act P t z = x) :
    r * s = t := by
  apply free P z
  rw [act_mul, h₂, h₁, h₃]

variable (a : U ⟶ W) (P : Fiber J W) (p : U ⟶ total P) (g : Pair a ⟶ J.X)

def Frames {V : Over S} (P : Fiber J V) (p : U ⟶ total P) (g : Pair a ⟶ J.X) : Prop := ∀ ⦃Z : Over S⦄ (u v : Z ⟶ U) (huv : u ≫ a = v ≫ a),
  act P (pair a u v huv ≫ g) (v ≫ p) = u ≫ p

lemma Frames.cocycle (h : Frames a P p g) : Cocycle a g :=
  fun _ u v w huv hvw => triangle P (h u v huv) (h v w hvw) (h u w (huv.trans hvw))

lemma exists_transition (hp : p ≫ π P = a) : ∃ g, Frames a P p g := by
  obtain ⟨g, hg, _⟩ := transitive P (p₂ a ≫ p) (p₁ a ≫ p)
    (by rw [Category.assoc, Category.assoc, hp, p₂_base])
  refine ⟨g, ?_⟩
  intro Z u v huv
  have h := congrArg (pair a u v huv ≫ ·) hg
  simpa only [← act_comp, pair, p₂, p₁, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using h

private abbrev point {Y : Over W.left} (u : Y ⟶ Excision.base a) :
    (Over.map W.hom).obj Y ⟶ U := (Over.map W.hom).map u ≫ (forgetBase a).hom

private lemma point_eq {Y : Over W.left} (u v : Y ⟶ Excision.base a) :
    point a u ≫ a = point a v ≫ a := by
  apply Over.OverMorphism.ext
  change (u.left ≫ 𝟙 _) ≫ a.left = (v.left ≫ 𝟙 _) ≫ a.left
  rw [Category.comp_id, Category.comp_id]
  exact (Over.w u).trans (Over.w v).symm

private def descendData (hg : Cocycle a g) :
    GroupScheme.Cocycle ((baseChange W.hom).obj J) (Excision.base a) where
  toFun {Y} u v := (baseChangePointsEquiv W.hom J Y).symm
    (pair a (point a u) (point a v) (point_eq a u v) ≫ g)
  naturality t u v := by
    apply (baseChangePointsEquiv W.hom J _).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply,
      ← Category.assoc]
    congr 1
    symm
    apply as_pair <;> simp only [p₁, p₂, Category.assoc, pair, pullback.lift_fst, pullback.lift_snd,
      point, Functor.map_comp]
  cocycle u v w := by rw [← hg _ _ _ (point_eq a u v) (point_eq a v w), map_mul]

private def overPoint (u : Z ⟶ U) {b : Z ⟶ W} (h : u ≫ a = b) :
    Excision.base b ⟶ Excision.base a := Over.homMk u.left (congrArg (·.left) h)

private lemma value (hg : Cocycle a g) (u v : Z ⟶ U) (huv : u ≫ a = v ≫ a) :
    ((descendData a g hg).toFun (overPoint a u rfl) (overPoint a v huv.symm)).left ≫
      pullback.fst J.X.hom W.hom = (pair a u v huv ≫ g).left := by
  rw [← baseChangePointsEquiv_left]
  simp only [descendData, MulEquiv.apply_symm_apply]
  let b := u ≫ a
  have h : pair a (point a (overPoint a u rfl)) (point a (overPoint a v huv.symm))
      (point_eq a _ _) = (forgetBase b).hom ≫ pair a u v huv := by
    symm
    apply as_pair
    · rw [Category.assoc, p₁, pair, pullback.lift_fst]
      apply Over.OverMorphism.ext
      change 𝟙 _ ≫ u.left = u.left ≫ 𝟙 _
      simp
    · rw [Category.assoc, p₂, pair, pullback.lift_snd]
      apply Over.OverMorphism.ext
      change 𝟙 _ ≫ v.left = v.left ≫ 𝟙 _
      simp
  rw [h, Category.assoc, Over.comp_left]
  exact Category.id_comp _

/-- Realize a transition cocycle for an fppf arrow by a torsor with a frame. -/
theorem realize [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [Flat a.left] [LocallyOfFinitePresentation a.left] [Surjective a.left]
    (hg : Cocycle a g) : ∃ (P : Fiber J W) (p : U ⟶ total P), p ≫ π P = a ∧ Frames a P p g := by
  have : Flat (Excision.base a).hom := ‹Flat a.left›
  have : LocallyOfFinitePresentation (Excision.base a).hom := ‹LocallyOfFinitePresentation a.left›
  have : Surjective (Excision.base a).hom := ‹Surjective a.left›
  have : IsAffineHom ((baseChange W.hom).obj J).X.hom := by
    exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom J.X.hom›
  have : Smooth ((baseChange W.hom).obj J).X.hom := by
    change Smooth (pullback.snd J.X.hom W.hom); infer_instance
  obtain ⟨P, x, hx⟩ := CocycleFppfDescent.exists_torsor (descendData a g hg)
  refine ⟨P, down P a x, down_π _ _ _, ?_⟩
  intro Z u v huv
  apply Over.OverMorphism.ext
  let u' := overPoint a u rfl
  let v' := overPoint a v huv.symm
  rw [act_left P _ _ (𝟙 _) ((descendData a g hg).toFun u' v') (v' ≫ x)
    (by rw [Category.id_comp]; exact (value a g hg u v huv).symm)
    (by rw [Category.id_comp, Over.comp_left, down_left]; rfl), Category.id_comp, hx,
    Over.comp_left, Over.comp_left, down_left]
  rfl

end Langlands.Ngo.Hitchin.ReductionLifting.Cover
