import Langlands.Ngo.Hitchin.LineTwistSheaf
import Langlands.GroupScheme.InvariantPullback

/-! # Actions commuting with the line bundle dilation -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {H : GroupScheme Y} {C C' Z : Over Y} {D : LineBundle Y}
  {δ : Dilation C} {δ' : Dilation C'}

/-- Equality on tests equipped with a frame suffices to identify two maps to the twist. -/
theorem LineTwist.chart_ext (T : LineTwist δ D) {x y : Z ⟶ T.bundle}
    (h : ∀ {U : Over Y} (f : U ⟶ Z) (e : LineFrame D U),
      T.chart e (f ≫ x) = T.chart e (f ≫ y)) : x = y := by
  apply (T.points Z).injective
  apply TwistedPoint.ext
  funext U f e
  have he := h f e
  change (T.points U (f ≫ x)).coord (𝟙 U) e = (T.points U (f ≫ y)).coord (𝟙 U) e at he
  rw [T.points_natural, T.points_natural] at he
  simpa only [TwistedPoint.restrict, Category.id_comp] using he

/-- An action on the untwisted space commutes with all changes of line frame. -/
def Dilation.Commutes (δ : Dilation C) (α : SchemeAction H C) : Prop :=
  ∀ {Z : Over Y} (r : Γ(Z.left, ⊤)ˣ) (h : Z ⟶ H.X) (x : Z ⟶ C),
    α.act h (δ.act r x) = δ.act r (α.act h x)

namespace Dilation.Commutes

variable {α : SchemeAction H C} (hc : δ.Commutes α) (T : LineTwist δ D)

/-- Apply the original action in every line frame. -/
def actPoint (h : Z ⟶ H.X) (x : TwistedPoint δ D Z) : TwistedPoint δ D Z where
  coord f e := α.act (f ≫ h) (x.coord f e)
  naturality f e g := by rw [SchemeAction.naturality, x.naturality, Category.assoc]
  changeFrame f e e' := by rw [x.changeFrame f e e', hc]

def actionHom : H.X ⊗ T.bundle ⟶ T.bundle :=
  (T.points _).symm (hc.actPoint (fst _ _) (T.points _ (snd _ _)))

theorem actionHom_chart (e : LineFrame D Z) (h : Z ⟶ H.X) (x : Z ⟶ T.bundle) :
    T.chart e (lift h x ≫ hc.actionHom T) = α.act h (T.chart e x) := by
  change (T.points _ (lift h x ≫ _)).coord (𝟙 Z) e = α.act h ((T.points Z x).coord (𝟙 Z) e)
  rw [T.points_natural, actionHom, Equiv.apply_symm_apply]
  have hx := T.points_natural (lift h x) (snd _ _)
  rw [lift_snd] at hx
  rw [hx]
  simp only [TwistedPoint.restrict, actPoint, Category.id_comp, lift_fst]

/-- The induced action of the same group scheme on the twisted bundle. -/
@[instance_reducible] def action : SchemeAction H T.bundle :=
  schemeActionOfPointLaws (H := H) (hc.actionHom T)
    (by
      intro Z x
      apply T.chart_ext
      intro U f e
      rw [← Category.assoc, comp_lift, MonObj.comp_one, actionHom_chart, SchemeAction.act_one])
    (by
      intro Z h h' x
      apply T.chart_ext
      intro U f e
      rw [← Category.assoc, comp_lift, MonObj.comp_mul, actionHom_chart, SchemeAction.act_mul,
        ← Category.assoc, comp_lift, ← Category.assoc, comp_lift, actionHom_chart, actionHom_chart])

theorem action_chart (e : LineFrame D Z) (h : Z ⟶ H.X) (x : Z ⟶ T.bundle) :
    T.chart e ((hc.action T).act h x) = α.act h (T.chart e x) :=
  hc.actionHom_chart T e h x

/-- An invariant equivariant morphism is still invariant after twisting. -/
theorem invariant (T' : LineTwist δ' D) {φ : C ⟶ C'} (hf : δ.Equivariant δ' φ)
    (hφ : α.IsInvariant φ) : (hc.action T).IsInvariant (hf.map T T') := by
  intro Z h x
  apply T'.chart_ext
  intro U f e
  rw [← Category.assoc, SchemeAction.naturality, hf.map_chart, action_chart, hφ,
    ← Category.assoc, hf.map_chart]

end Dilation.Commutes

end Langlands.Ngo.Hitchin
