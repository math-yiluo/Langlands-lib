import Langlands.GroupScheme.SectionScalingEvaluation
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # The action on the total space of the section group -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Scaling.Data

variable {S : Scheme.{u}} {G H : GroupScheme S} {C Z T : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    {U : Z.left.Opens} {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    {a : SchemeAction H Z} {d : SchemeAction H C}
    (D : Data b χ ε U f a d)

private theorem eval_eq {x y : T ⟶ Z} {j : T ⟶ total b ε}
    (hx : param j = x ≫ χ) (hy : param j = y ≫ χ) (e : x = y) :
    eval f j x hx = eval f j y hy := by subst y; rfl

include D

private theorem translate_one (j : T ⟶ total b ε) : D.translate 1 j = j := by
  apply Scaling.ext
  · rw [D.translate_param, d.act_one]
  · rw [D.translate_incl]
    have he : param j = (param j ≫ ε) ≫ χ := by rw [Category.assoc, D.sec, Category.comp_id]
    refine Eq.trans ?_ (eval_section D.extension D.orbit D.sec j _ he)
    apply eval_eq (f := f)
    rw [origin, inv_one, d.act_one, a.act_one]

private theorem translate_hom (h : T ⟶ H.X) (c : T ⟶ C) :
    ∃ e : (Over.mk c.left ⟶ (fibreGroup b ε).X) →*
        (Over.mk (d.act h c).left ⟶ (fibreGroup b ε).X),
      ∀ j, (D.translate h (totalPoint (J := fibreGroup b ε) c j)).left = (e j).left := by
  let J := fibreGroup b ε
  let c' := d.act h c
  let L : (Over.mk c.left ⟶ J.X) → (Over.mk c'.left ⟶ J.X) := fun j =>
    Over.homMk (D.translate h (totalPoint (J := J) c j)).left
      (congrArg Over.Hom.left ((D.translate_param h _).trans
        (congrArg (d.act h) (totalPoint_param c j))))
  have hc : c' = (c' ≫ ε) ≫ χ := by rw [Category.assoc, D.sec, Category.comp_id]
  let i := evalHom f (c' ≫ ε) c' hc
  have hi (j : Over.mk c'.left ⟶ J.X) : i j = incl (totalPoint (J := J) c' j) := by
    unfold i
    rw [evalHom_apply, eval_section D.extension D.orbit D.sec]
  have hinj : Function.Injective i := by
    intro j k hjk
    rw [hi, hi] at hjk
    have he := Scaling.ext ((totalPoint_param c' j).trans (totalPoint_param c' k).symm) hjk
    have h := congrArg Over.Hom.left he
    exact Over.OverMorphism.ext h
  let e := evalHom f (origin a d ε h c) c (D.origin_param h c)
  have hL (j : Over.mk c.left ⟶ J.X) : i (L j) = e j := by
    have ht : totalPoint (J := J) c' (L j) = D.translate h (totalPoint (J := J) c j) :=
      Over.OverMorphism.ext rfl
    unfold e
    rw [hi, ht, D.translate_incl, evalHom_apply]
    apply eval_eq (f := f)
    rw [totalPoint_param]
  refine ⟨⟨⟨L, hinj ?_⟩, ?_⟩, fun _ => rfl⟩
  · rw [hL, map_one, map_one]
  · intro j k
    apply hinj
    rw [hL, map_mul, map_mul, hL, hL]

private theorem unique_point (σ : SchemeAction H (total b ε)) (hσ : IsSectionScaling b χ ε f a d σ)
    (h : T ⟶ H.X) (j : T ⟶ total b ε) : σ.act h j = D.translate h j := by
  apply Scaling.ext
  · exact (hσ.1 h j).trans (D.translate_param h j).symm
  · let x := origin a d ε h (param j)
    have he : a.act h x = d.act h (param j) ≫ ε := by
      unfold x origin
      rw [← a.act_mul, mul_inv_cancel, a.act_one]
    have hc : param (σ.act h j) = (d.act h (param j) ≫ ε) ≫ χ := by
      rw [Category.assoc, D.sec, Category.comp_id]
      exact hσ.1 h j
    have hx : param (σ.act h j) = a.act h x ≫ χ := by rw [he, hc]
    rw [D.translate_incl, ← eval_section D.extension D.orbit D.sec _ _ hc]
    refine (eval_eq (f := f) hc hx he.symm).trans ?_
    exact hσ.2.2 h x j (congrArg Over.Hom.left (D.origin_param h (param j)))
      (congrArg Over.Hom.left hx)

variable [IsSeparated G.X.hom] [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left]
    [QuasiCompact (sectionOrbit b ε).left] [Flat H.X.hom] [Flat (fibreGroup b ε).X.hom]

private theorem translate_mul (h k : T ⟶ H.X) (j : T ⟶ total b ε) :
    D.translate (h * k) j = D.translate h (D.translate k j) := by
  apply Scaling.ext
  · rw [D.translate_param, D.translate_param, D.translate_param, d.act_mul]
  · rw [D.translate_incl, D.translate_incl]
    have hy : d.act k (param j) = origin a d ε h (param (D.translate k j)) ≫ χ :=
      (D.translate_param k j).symm.trans (D.origin_param _ _)
    refine Eq.trans ?_ (D.eval_translate _ _ _ hy).symm
    apply eval_eq (f := f)
    rw [origin, origin, D.translate_param, d.act_mul, mul_inv_rev, a.act_mul]

@[instance_reducible] def action : SchemeAction H (total b ε) :=
  schemeActionOfPointLaws (D.translate (fst H.X (total b ε)) (snd H.X (total b ε)))
    (by
      intro V j
      rw [D.translate_natural, lift_fst, lift_snd, D.translate_one])
    (by
      intro V h k j
      simp only [D.translate_natural, lift_fst, lift_snd, D.translate_mul])

theorem action_act (h : T ⟶ H.X) (j : T ⟶ total b ε) :
    D.action.act h j = D.translate h j := by
  change lift h j ≫ D.translate (fst H.X (total b ε)) (snd H.X (total b ε)) = _
  rw [D.translate_natural, lift_fst, lift_snd]

theorem isScaling : IsSectionScaling b χ ε f a d D.action := by
  refine ⟨?_, ?_, ?_⟩
  · intro V h j
    rw [D.action_act]
    exact D.translate_param h j
  · intro V h c
    obtain ⟨e, he⟩ := D.translate_hom h c
    exact ⟨e, fun j => (congrArg Over.Hom.left (D.action_act h _)).trans (he j)⟩
  · intro V h x j hj
    rw [D.action_act]
    intro hj'
    have hx : param j = x ≫ χ := Over.OverMorphism.ext hj
    have hy : d.act h (param j) = a.act h x ≫ χ := by rw [D.covers, hx]
    refine (D.eval_translate h j _ hy).trans ?_
    exact eval_eq (f := f) _ hx (by rw [← a.act_mul, inv_mul_cancel, a.act_one])

theorem unique (σ : SchemeAction H (total b ε)) (hσ : IsSectionScaling b χ ε f a d σ) :
    σ = D.action := by
  apply ModObj.ext
  have he := D.unique_point σ hσ (fst _ _) (snd _ _)
  rw [SchemeAction.act, lift_fst_snd, Category.id_comp] at he
  exact he

end Scaling.Data

theorem sectionScaling : SectionScalingStatement.{u} := by
  intro S G H Z C _ _ b χ ε _ _ _ U hi hs ho f hf he a d hc hd
  let D : Scaling.Data b χ ε U f a d := ⟨hi, hs, ho, hf, he, hc, hd⟩
  exact ⟨D.action, D.isScaling, D.unique⟩

end Langlands.GroupScheme.ActionStabilizer
