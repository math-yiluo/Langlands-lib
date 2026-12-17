import Langlands.GroupScheme.SectionScalingPoints

/-! # Evaluation after translation by a commuting action -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer.Scaling
open RelativeLevi SchemeAction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G H : GroupScheme S} {C Z T V : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    {U : Z.left.Opens} {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    {a : SchemeAction H Z} {d : SchemeAction H C}

/-- The algebraic hypotheses on the comparison and the two actions. -/
structure Data (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (U : Z.left.Opens)
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (a : SchemeAction H Z) (d : SchemeAction H C) : Prop where
  inv : b.hom ≫ χ = snd G.X Z ≫ χ
  sec : ε ≫ χ = 𝟙 C
  orbit : Set.range (sectionOrbit b ε).left ⊆ U
  extension : IsSectionExtension b χ ε U f
  equivariant : IsEquivariantExtension b χ ε f
  comm : ∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (x : T ⟶ Z),
    a.act h (b.act g x) = b.act g (a.act h x)
  covers : ∀ {T : Over S} (h : T ⟶ H.X) (x : T ⟶ Z), a.act h x ≫ χ = d.act h (x ≫ χ)

namespace Data

variable (D : Data b χ ε U f a d)

def origin (a : SchemeAction H Z) (d : SchemeAction H C) (ε : C ⟶ Z)
    (h : T ⟶ H.X) (c : T ⟶ C) : T ⟶ Z := a.act h⁻¹ (d.act h c ≫ ε)

include D

theorem origin_param (h : T ⟶ H.X) (c : T ⟶ C) : c = origin a d ε h c ≫ χ := by
  rw [origin, D.covers, Category.assoc, D.sec, Category.comp_id, ← d.act_mul, inv_mul_cancel,
    d.act_one]

def translate (h : T ⟶ H.X) (j : T ⟶ total b ε) : T ⟶ total b ε :=
  pack ε (d.act h (param j)) (eval f j _ (D.origin_param h (param j))) (by
    have he := congrArg (a.act h) (eval_fixed (f := f) j _ (D.origin_param h (param j)))
    rw [D.comm, show a.act h (origin a d ε h (param j)) = d.act h (param j) ≫ ε by
      rw [origin, ← a.act_mul, mul_inv_cancel, a.act_one]] at he
    exact he)

theorem translate_param (h : T ⟶ H.X) (j : T ⟶ total b ε) :
    param (D.translate h j) = d.act h (param j) := pack_param _ _ _

theorem translate_incl (h : T ⟶ H.X) (j : T ⟶ total b ε) :
    incl (D.translate h j) = eval f j _ (D.origin_param h (param j)) := pack_incl _ _ _

theorem translate_natural (p : V ⟶ T) (h : T ⟶ H.X) (j : T ⟶ total b ε) :
    p ≫ D.translate h j = D.translate (p ≫ h) (p ≫ j) := by
  apply Scaling.ext
  · change (p ≫ D.translate h j) ≫ _ = _
    rw [Category.assoc, show D.translate h j ≫ _ = _ from D.translate_param h j,
      d.naturality, D.translate_param, param, param, Category.assoc]
  · rw [incl_comp, D.translate_incl, D.translate_incl]
    apply eval_naturality _ _ _ _ _ _ _ rfl
    rw [origin, origin, a.naturality, GrpObj.comp_inv, ← Category.assoc p (d.act _ _),
      d.naturality, param, param, Category.assoc p j]

theorem inverse_param (h : T ⟶ H.X) (j : T ⟶ total b ε) (y : T ⟶ Z)
    (hy : d.act h (param j) = y ≫ χ) :
    param j = a.act h⁻¹ y ≫ χ := by
  rw [D.covers, ← hy, ← d.act_mul, inv_mul_cancel, d.act_one]

theorem eval_at_translate (h : T ⟶ H.X) (j : T ⟶ total b ε) (y : T ⟶ Z)
    (hy : d.act h (param j) = y ≫ χ) (g : T ⟶ G.X)
    (hg : b.act g (y ≫ χ ≫ ε) = y) :
    eval f (D.translate h j) y ((D.translate_param h j).trans hy) =
      eval f j (a.act h⁻¹ y) (D.inverse_param h j y hy) := by
  let c := d.act h (param j)
  have e : b.act g (c ≫ ε) = y := by rw [show c = y ≫ χ from hy, Category.assoc, hg]
  have e' : b.act g (origin a d ε h (param j)) = a.act h⁻¹ y := by
    rw [origin, ← D.comm, e]
  have hc : param (D.translate h j) = (c ≫ ε) ≫ χ := by
    rw [Category.assoc, D.sec, Category.comp_id, D.translate_param]
  have conjugate (k : T ⟶ total b ε) (x z : T ⟶ Z) (hx : param k = x ≫ χ)
      (hz : param k = z ≫ χ) (he : b.act g x = z) :
      eval f k z hz = g * eval f k x hx * g⁻¹ := by
    subst z
    exact D.equivariant g x k.left (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hz)
  rw [conjugate _ _ _ hc _ e, conjugate _ _ _ (D.origin_param h (param j)) _ e',
    eval_section D.extension D.orbit D.sec, D.translate_incl]

variable [IsSeparated G.X.hom] [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left]
    [QuasiCompact (sectionOrbit b ε).left]

theorem eval_flat (h : T ⟶ H.X) (j : T ⟶ total b ε) (y : T ⟶ Z) [Flat y.left]
    (hy : d.act h (param j) = y ≫ χ) :
    eval f (D.translate h j) y ((D.translate_param h j).trans hy) =
      eval f j (a.act h⁻¹ y) (D.inverse_param h j y hy) := by
  let o := sectionOrbit b ε
  let W := Over.mk (pullback.fst y.left o.left ≫ T.hom)
  let p : W ⟶ T := Over.homMk (pullback.fst y.left o.left) rfl
  let q : W ⟶ G.X ⊗ C := Over.homMk (pullback.snd y.left o.left)
    (by rw [← o.w, ← Category.assoc, ← pullback.condition, Category.assoc, y.w]; rfl)
  have hp : p ≫ y = q ≫ o := Over.OverMorphism.ext pullback.condition
  have hg : b.act (q ≫ fst G.X C) ((p ≫ y) ≫ χ ≫ ε) = p ≫ y := by
    rw [hp, Category.assoc, ← Category.assoc o, sectionOrbit_comp b χ ε D.inv D.sec]
    exact (b.naturality q (fst G.X C) (snd G.X C ≫ ε)).symm
  have he : d.act (p ≫ h) (param (p ≫ j)) = (p ≫ y) ≫ χ := by
    simpa only [d.naturality, param, Category.assoc] using congrArg (p ≫ ·) hy
  apply SchematicHomEquality.over_hom_ext _ _ (pullback.fst y.left o.left)
  have h₁ := eval_naturality (f := f) p _ _ ((D.translate_param h j).trans hy) _ _
    ((D.translate_param _ _).trans he) (D.translate_natural p h j) rfl
  have h₂ := eval_naturality (f := f) p _ _ (D.inverse_param h j y hy) _ _
    (D.inverse_param _ _ _ he) rfl (by rw [a.naturality, GrpObj.comp_inv])
  exact congrArg Over.Hom.left (h₁.trans ((D.eval_at_translate _ _ _ he _ hg).trans h₂.symm))

variable [Flat H.X.hom] [Flat (fibreGroup b ε).X.hom]

/-- The universal family of triples `(h,y,j)` with `h⋅param(j) = χ(y)`
is flat over `Z`. Pull its identity back along any given triple. -/
theorem eval_translate (h : T ⟶ H.X) (j : T ⟶ total b ε) (y : T ⟶ Z)
    (hy : d.act h (param j) = y ≫ χ) :
    eval f (D.translate h j) y ((D.translate_param h j).trans hy) =
      eval f j (a.act h⁻¹ y) (D.inverse_param h j y hy) := by
  let W := Over.mk (pullback.snd H.X.hom Z.hom ≫ Z.hom)
  let t : W ⟶ H.X := Over.homMk (pullback.fst H.X.hom Z.hom) pullback.condition
  let x : W ⟶ Z := Over.homMk (pullback.snd H.X.hom Z.hom) rfl
  let c := d.act t⁻¹ (x ≫ χ)
  let J := fibreGroup b ε
  let r := pullback.snd J.X.hom c.left
  let L := Over.mk (r ≫ W.hom)
  let q : L ⟶ W := Over.homMk r rfl
  let k : L ⟶ total b ε := Over.homMk (pullback.fst J.X.hom c.left) (by
    change pullback.fst J.X.hom c.left ≫ J.X.hom ≫ C.hom = r ≫ W.hom
    rw [← Category.assoc, pullback.condition, Category.assoc, c.w])
  have hk : param k = q ≫ c := Over.OverMorphism.ext pullback.condition
  have he : d.act (q ≫ t) (param k) = (q ≫ x) ≫ χ := by
    rw [hk, ← d.naturality, show d.act t c = x ≫ χ by
      unfold c
      rw [← d.act_mul, mul_inv_cancel, d.act_one],
      Category.assoc]
  have : Flat (q ≫ x).left := inferInstanceAs (Flat (r ≫ pullback.snd H.X.hom Z.hom))
  have E := D.eval_flat _ _ _ he
  let w : T ⟶ W := Over.homMk (pullback.lift h.left y.left (h.w.trans y.w.symm))
    (by change _ ≫ pullback.snd H.X.hom Z.hom ≫ Z.hom = _
        rw [pullback.lift_snd_assoc, y.w])
  have ht : w ≫ t = h := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hx : w ≫ x = y := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hc : param j = w ≫ c := by
    unfold c
    rw [d.naturality, GrpObj.comp_inv, ht, ← Category.assoc w x, hx, ← hy, ← d.act_mul,
      inv_mul_cancel, d.act_one]
  let l := pullback.lift j.left w.left (show j.left ≫ J.X.hom = w.left ≫ c.left
    from congrArg Over.Hom.left hc)
  let p : T ⟶ L := Over.homMk l (by
    change l ≫ r ≫ W.hom = T.hom
    rw [← Category.assoc, show l ≫ r = w.left from pullback.lift_snd _ _ _, w.w])
  have hp : p ≫ q = w := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hj : p ≫ k = j := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have ha : p ≫ q ≫ t = h := by rw [← Category.assoc, hp, ht]
  have hb : p ≫ q ≫ x = y := by rw [← Category.assoc, hp, hx]
  have h₁ := eval_naturality (f := f) p _ _ ((D.translate_param _ _).trans he) _ _
    ((D.translate_param h j).trans hy) (by rw [D.translate_natural, ha, hj]) hb
  have h₂ := eval_naturality (f := f) p _ _ (D.inverse_param _ _ _ he) _ _
    (D.inverse_param h j y hy) hj (by rw [a.naturality, GrpObj.comp_inv, ha, hb])
  exact h₁.symm.trans ((congrArg (p ≫ ·) E).trans h₂)

end Data
end Langlands.GroupScheme.ActionStabilizer.Scaling
