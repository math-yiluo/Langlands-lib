import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Pullbacks of fibre squares in the CoGrothendieck construction -/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace Langlands.CategoryTheory.CoGrothendieck

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped _root_.CategoryTheory.Bicategory

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

/-- Composing an arrow with base `s` into an object of the fibre over `S` with
the image of a fibre arrow `f` gives the arrow with base `s` whose fibre
component is followed by the reindexing of `f` along `s`. -/
theorem mk_comp_ι_map {T S : 𝒮} {X : F.obj ⟨op T⟩} {V U : F.obj ⟨op S⟩} (s : T ⟶ S)
    (α : X ⟶ (F.map s.op.toLoc).toFunctor.obj V) (f : V ⟶ U) :
    (⟨s, α⟩ : (⟨T, X⟩ : ∫ᶜ F) ⟶ (ι F S).obj V) ≫ (ι F S).map f =
      ⟨s, α ≫ (F.map s.op.toLoc).toFunctor.map f⟩ := by
  let c : (⟨T, (F.map s.op.toLoc).toFunctor.obj U⟩ : ∫ᶜ F) ⟶ (⟨S, U⟩ : ∫ᶜ F) := ⟨s, 𝟙 _⟩
  have h := Hom.congr (Category.comp_id c)
  simp only [categoryStruct_comp_fiber, categoryStruct_id_fiber, categoryStruct_id_base,
    Category.id_comp, c] at h
  have h' := (congrArg (· ≫ (F.mapComp (𝟙 S).op.toLoc s.op.toLoc).inv.toNatTrans.app U)
      ((F.map s.op.toLoc).toFunctor.map_comp f ((F.mapId ⟨op S⟩).inv.toNatTrans.app U))).trans
    ((Category.assoc _ _ _).trans (congrArg ((F.map s.op.toLoc).toFunctor.map f ≫ ·) h))
  refine Hom.ext _ _ (Category.comp_id s) ((congrArg (α ≫ ·) h').trans ?_)
  exact (Category.assoc _ _ _).symm

/-- The arrows lifting a cone over the images of a fibre cospan. -/
private theorem exists_unique_lift {S : 𝒮} {P V W U : F.obj ⟨op S⟩} {p₁ : P ⟶ V}
    {p₂ : P ⟶ W} {f : V ⟶ U} {g : W ⟶ U}
    (h : ∀ ⦃T : 𝒮⦄ (s : T ⟶ S), IsPullback ((F.map s.op.toLoc).toFunctor.map p₁)
      ((F.map s.op.toLoc).toFunctor.map p₂) ((F.map s.op.toLoc).toFunctor.map f)
      ((F.map s.op.toLoc).toFunctor.map g))
    {Z : ∫ᶜ F} (a : Z ⟶ (ι F S).obj V) (b : Z ⟶ (ι F S).obj W)
    (hab : a ≫ (ι F S).map f = b ≫ (ι F S).map g) :
    ∃ l : Z ⟶ (ι F S).obj P, l ≫ (ι F S).map p₁ = a ∧ l ≫ (ι F S).map p₂ = b ∧
      ∀ m : Z ⟶ (ι F S).obj P, m ≫ (ι F S).map p₁ = a → m ≫ (ι F S).map p₂ = b → m = l := by
  obtain ⟨T, X⟩ := Z
  change (⟨T, X⟩ : ∫ᶜ F) ⟶ ⟨S, V⟩ at a
  change (⟨T, X⟩ : ∫ᶜ F) ⟶ ⟨S, W⟩ at b
  obtain ⟨s, α⟩ := a
  obtain ⟨t, β⟩ := b
  have hab' : (⟨s, α ≫ (F.map s.op.toLoc).toFunctor.map f⟩ : (⟨T, X⟩ : ∫ᶜ F) ⟶ ⟨S, U⟩) =
      ⟨t, β ≫ (F.map t.op.toLoc).toFunctor.map g⟩ :=
    (mk_comp_ι_map s α f).symm.trans (hab.trans (mk_comp_ι_map t β g))
  have hst : s = t := congrArg Hom.base hab'
  subst hst
  have hαβ : α ≫ (F.map s.op.toLoc).toFunctor.map f =
      β ≫ (F.map s.op.toLoc).toFunctor.map g := by
    simpa using Hom.congr hab'
  obtain ⟨γ, hγ₁, hγ₂⟩ : ∃ γ, γ ≫ (F.map s.op.toLoc).toFunctor.map p₁ = α ∧
      γ ≫ (F.map s.op.toLoc).toFunctor.map p₂ = β :=
    ⟨(h s).lift α β hαβ, (h s).lift_fst _ _ _, (h s).lift_snd _ _ _⟩
  refine ⟨⟨s, γ⟩, (mk_comp_ι_map s γ p₁).trans (by subst hγ₁; rfl),
    (mk_comp_ι_map s γ p₂).trans (by subst hγ₂; rfl), ?_⟩
  intro m hm₁ hm₂
  change (⟨T, X⟩ : ∫ᶜ F) ⟶ ⟨S, P⟩ at m
  obtain ⟨r, μ⟩ := m
  have h₁ : (⟨r, μ ≫ (F.map r.op.toLoc).toFunctor.map p₁⟩ : (⟨T, X⟩ : ∫ᶜ F) ⟶ ⟨S, V⟩) =
      ⟨s, α⟩ := (mk_comp_ι_map r μ p₁).symm.trans hm₁
  have h₂ : (⟨r, μ ≫ (F.map r.op.toLoc).toFunctor.map p₂⟩ : (⟨T, X⟩ : ∫ᶜ F) ⟶ ⟨S, W⟩) =
      ⟨s, β⟩ := (mk_comp_ι_map r μ p₂).symm.trans hm₂
  have hrs : r = s := congrArg Hom.base h₁
  subst hrs
  have h₁' : μ ≫ (F.map r.op.toLoc).toFunctor.map p₁ = α := by simpa using Hom.congr h₁
  have h₂' : μ ≫ (F.map r.op.toLoc).toFunctor.map p₂ = β := by simpa using Hom.congr h₂
  have hμ : μ = γ := (h r).hom_ext (h₁'.trans hγ₁.symm) (h₂'.trans hγ₂.symm)
  subst hμ
  rfl

/-- A square in one fibre whose images under all reindexing functors are
pullbacks is a pullback in the CoGrothendieck construction. -/
theorem isPullback_ι_map {S : 𝒮} {P V W U : F.obj ⟨op S⟩} {p₁ : P ⟶ V} {p₂ : P ⟶ W}
    {f : V ⟶ U} {g : W ⟶ U} (w : p₁ ≫ f = p₂ ≫ g)
    (h : ∀ ⦃T : 𝒮⦄ (s : T ⟶ S), IsPullback ((F.map s.op.toLoc).toFunctor.map p₁)
      ((F.map s.op.toLoc).toFunctor.map p₂) ((F.map s.op.toLoc).toFunctor.map f)
      ((F.map s.op.toLoc).toFunctor.map g)) :
    IsPullback ((ι F S).map p₁) ((ι F S).map p₂) ((ι F S).map f) ((ι F S).map g) := by
  have hw : (ι F S).map p₁ ≫ (ι F S).map f = (ι F S).map p₂ ≫ (ι F S).map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun c => (exists_unique_lift h c.fst c.snd c.condition).choose)
    (fun c => (exists_unique_lift h c.fst c.snd c.condition).choose_spec.1)
    (fun c => (exists_unique_lift h c.fst c.snd c.condition).choose_spec.2.1)
    (fun c m h₁ h₂ => (exists_unique_lift h c.fst c.snd c.condition).choose_spec.2.2 m h₁ h₂)

end Langlands.CategoryTheory.CoGrothendieck
