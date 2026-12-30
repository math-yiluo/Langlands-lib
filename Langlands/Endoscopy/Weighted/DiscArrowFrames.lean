import Langlands.Ngo.Hitchin.DiscLoopArrows

/-! # Open frames of the arrows in discrete loop coordinates -/

noncomputable section
universe u v w
open CategoryTheory

namespace Langlands.Ngo.Hitchin.DiscProduct.FramedAction

open DiscFrames

variable {Y Z T U C : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
  [Category.{u} T] [Category.{u} U] [Category.{u} C]
  {r : T ⥤ U} {A : Z} {P : U} {t : Y × T ⥤ T}
  {ι : Type u} {V W : ι → Type (u+1)}
  [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {L : ∀ i, Z ⥤ W i} {D : ∀ i, V i ⥤ W i}
  (e : Y ≌ Patches L D) (d : C ≌ StructuredArrow P r)
  (B : FramedAction (onOpen e) r A P t)
  {I : Type v} {J : Type w}
  (ℓ : Modifications L D A ≌ Discrete I) (m : C ≌ Discrete J)
  (sm : I → J → J)
  (hs : ∀ l c, sm (ℓ.functor.obj l).as (m.functor.obj c).as =
    (m.functor.obj ((act e d B).obj (l, c))).as)
  (x y : J) (R : Y)

local notation "M₀" => m.inverse.obj (Discrete.mk x)
local notation "N₀" => m.inverse.obj (Discrete.mk y)
local notation "g₀" => fun i : I => Functor.obj (DiscFrames.glue e A) (ℓ.inverse.obj (Discrete.mk i))

variable [IsGroupoid Z] [IsGroupoid U]

/-- The arrow out of the translate, before shifting the target twist back. -/
def discreteRealization : DiscreteArrows sm x y R g₀ ≃
    ((translate t (d.functor.obj M₀).right).obj R ⟶ (d.functor.obj N₀).right) :=
  (discreteArrowsEquiv e d B ℓ m sm hs x y R).trans
    (Representative.quotientEquiv e d B M₀ N₀ R)

private lemma inverse_label {H : Type*} [Category* H] {K : Type*} (a : H ≌ Discrete K) (k : K) :
      (a.functor.obj (a.inverse.obj ⟨k⟩)).as = k :=
    Discrete.eq_of_hom (a.counitIso.app ⟨k⟩).hom

/-- The open frame of a discrete translating label is transported along
its *specified* comparison of global gluings. -/
theorem discrete_frame_spec (p : DiscreteArrows sm x y R g₀) :
    B.identify R _ (d.functor.obj M₀).hom
      ((glueFrame e (ℓ.inverse.obj ⟨p.1.val⟩)).inv ≫ (onOpen e).map p.2.hom) ≫
        r.map (discreteRealization e d B ℓ m sm hs x y R p) = (d.functor.obj N₀).hom := by
  let v : Representative e d B M₀ N₀ R := {
    source := ⟨ℓ.inverse.obj ⟨p.1.val⟩, p.2⟩
    arrow := m.functor.preimage (eqToHom (by
      apply Discrete.ext
      rw [← hs, inverse_label, inverse_label, inverse_label]
      exact p.1.property)) }
  exact v.frame_spec

/-- Shift the target through any specified equivalence of arrow types. -/
theorem discrete_shift_spec {K : Type u}
    (g : K ≃ ((translate t (d.functor.obj M₀).right).obj R ⟶ (d.functor.obj N₀).right))
    (p : DiscreteArrows sm x y R g₀) :
    B.identify R _ (d.functor.obj M₀).hom
      ((glueFrame e (ℓ.inverse.obj ⟨p.1.val⟩)).inv ≫ (onOpen e).map p.2.hom) ≫
        r.map (g (((discreteRealization e d B ℓ m sm hs x y R).trans g.symm) p)) =
        (d.functor.obj N₀).hom := by
  rw [Equiv.trans_apply, g.apply_symm_apply]
  exact discrete_frame_spec e d B ℓ m sm hs x y R p

end Langlands.Ngo.Hitchin.DiscProduct.FramedAction
