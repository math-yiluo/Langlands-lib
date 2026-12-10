import Langlands.Geometry.PullbackComparisonCoherence
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Composition of pullback comparisons and their conjugates -/

open CategoryTheory Opposite

universe v v₁ v₂ u u₁ u₂

namespace CategoryTheory.PullbackFamily

variable {C : Type u} [Category.{v} C]
  {A : C → Type u₁} [∀ X, Category.{v₁} (A X)]
  {B : C → Type u₂} [∀ X, Category.{v₂} (B X)]

/-- Pushforwards with their adjunctions to a family of pullbacks and the conjugate composition
comparisons. The specified composition isomorphisms have direction `(f ≫ g)₊ ≅ f₊ ⋙ g₊`. -/
structure AdjointData (P : Data A) where
  right : Data (fun X : Cᵒᵖ ↦ A X.unop)
  adj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P.pull f ⊣ right.pull f.op
  conjugateComp : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
    conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (P.compIso f g).hom =
      (right.compIso g.op f.op).inv

namespace Comparison

variable {P : Data A} {Q : Data B} {F : ∀ X, A X ⥤ B X} {G : ∀ X, B X ⥤ A X}
  (p : AdjointData P) (q : AdjointData Q) (adj : ∀ X, F X ⊣ G X)

/-- Conjugate the pullback comparison along the adjunctions for the pullbacks and the
functors being compared. -/
def conjugate (α : Comparison P Q F) :
    Comparison q.right p.right (fun X ↦ G X.unop) := fun {_ _} f ↦
  conjugateEquiv ((p.adj f.unop).comp (adj _)) ((adj _).comp (q.adj f.unop)) (α f.unop)

private theorem conjugate_associator_inv
    {E₀ E₁ E₂ E₃ : Type*} [Category* E₀] [Category* E₁] [Category* E₂] [Category* E₃]
    {L₁ : E₀ ⥤ E₁} {R₁ : E₁ ⥤ E₀} {L₂ : E₁ ⥤ E₂} {R₂ : E₂ ⥤ E₁}
    {L₃ : E₂ ⥤ E₃} {R₃ : E₃ ⥤ E₂}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (c : L₃ ⊣ R₃) :
    conjugateEquiv ((a.comp b).comp c) (a.comp (b.comp c)) (Functor.associator _ _ _).inv =
      (Functor.associator _ _ _).inv := by
  apply (cancel_epi (Functor.associator R₃ R₂ R₁).hom).mp
  rw [← conjugateEquiv_associator_hom a b c, conjugateEquiv_comp,
    Iso.inv_hom_id, conjugateEquiv_id, conjugateEquiv_associator_hom, Iso.hom_inv_id]

/-- The pullback composition equation follows from the composition equation for the conjugate
pushforward comparisons. -/
theorem respectsComposition_of_conjugate {α : Comparison P Q F}
    (h : RespectsComposition (conjugate p q adj α)) : RespectsComposition α := by
  intro X Y Z f g M
  let a := (adj Z).comp (q.adj (f ≫ g))
  let b := ((p.adj g).comp (p.adj f)).comp (adj X)
  have hr (N : B X) := h g.op f.op N
  suffices hs :
      α (f ≫ g) ≫ Functor.whiskerRight (P.compIso f g).hom (F X) =
        Functor.whiskerLeft (F Z) (Q.compIso f g).hom ≫
          (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (α g) (Q.pull f) ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (P.pull g) (α f) ≫
          (Functor.associator _ _ _).inv by
    have hm := congr_app hs M
    simpa only [NatTrans.comp_app, Functor.comp_obj, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.comp_id, Category.id_comp] using hm
  apply (conjugateEquiv b a).injective
  rw [← conjugateEquiv_comp _ ((p.adj (f ≫ g)).comp (adj X)) _,
    conjugateEquiv_whiskerRight, p.conjugateComp]
  rw [← conjugateEquiv_comp _ ((adj Z).comp ((q.adj g).comp (q.adj f))) _,
    ← conjugateEquiv_comp _ (((adj Z).comp (q.adj g)).comp (q.adj f)) _,
    ← conjugateEquiv_comp _ (((p.adj g).comp (adj Y)).comp (q.adj f)) _,
    ← conjugateEquiv_comp _ ((p.adj g).comp ((adj Y).comp (q.adj f))) _,
    ← conjugateEquiv_comp _ ((p.adj g).comp ((p.adj f).comp (adj X))) _]
  rw [conjugate_associator_inv, conjugateEquiv_whiskerLeft,
    conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight,
    conjugate_associator_inv, conjugateEquiv_whiskerLeft, q.conjugateComp]
  ext1
  funext N
  simp only [NatTrans.comp_app, Functor.comp_obj, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc]
  let β := conjugate p q adj α
  let e := (q.right.compIso g.op f.op).app N
  let d := (p.right.compIso g.op f.op).app ((G X).obj N)
  change d.inv ≫ (β (g.op ≫ f.op)).app N =
    (p.right.pull g.op).map ((β f.op).app N) ≫
      (β g.op).app ((q.right.pull f.op).obj N) ≫ (G Z).map e.inv
  have hN := hr N
  change (β (g.op ≫ f.op)).app N ≫ (G Z).map e.hom =
    d.hom ≫ (p.right.pull g.op).map ((β f.op).app N) ≫
      (β g.op).app ((q.right.pull f.op).obj N) at hN
  apply (cancel_mono ((G Z).map e.hom)).mp
  rw [Category.assoc, hN, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, e.inv_hom_id]
  change _ = _ ≫ _ ≫ (G Z).map (𝟙 ((q.right.pull g.op).obj ((q.right.pull f.op).obj N)))
  rw [(G Z).map_id, Category.comp_id]

end Comparison

end CategoryTheory.PullbackFamily
