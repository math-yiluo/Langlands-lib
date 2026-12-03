import Mathlib.CategoryTheory.Whiskering

/-! # Restriction of pullback transformations along comparison squares -/

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ v₁ v₂ v₃ v₄ v₅ v₆ v₇

namespace Langlands.Geometry.FunctorPullbackComparison

open CategoryTheory

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] {D₁ : Type u₄} [Category.{v₄} D₁]
  {D₂ : Type u₅} [Category.{v₅} D₂] {D₃ : Type u₆} [Category.{v₆} D₃]
  {E : Type u₇} [Category.{v₇} E]

/-- Restrict a transformation across a square of functors using the specified comparison. -/
def restrictPullback {S₁ : C₁ ⥤ D₁} {S₂ : C₂ ⥤ D₂} {f : C₁ ⥤ C₂} {F : D₁ ⥤ D₂}
    {P₁ : D₁ ⥤ E} {P₂ : D₂ ⥤ E} (d : P₁ ⟶ F ⋙ P₂) (s : S₁ ⋙ F ⟶ f ⋙ S₂) :
    S₁ ⋙ P₁ ⟶ f ⋙ S₂ ⋙ P₂ :=
  Functor.whiskerLeft S₁ d ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight s P₂ ≫ (Functor.associator _ _ _).hom

private theorem restrictPullback_app {S₁ : C₁ ⥤ D₁} {S₂ : C₂ ⥤ D₂}
    {f : C₁ ⥤ C₂} {F : D₁ ⥤ D₂} {P₁ : D₁ ⥤ E} {P₂ : D₂ ⥤ E}
    (d : P₁ ⟶ F ⋙ P₂) (s : S₁ ⋙ F ⟶ f ⋙ S₂) (A : C₁) :
    (restrictPullback d s).app A = d.app (S₁.obj A) ≫ P₂.map (s.app A) := by
  simp [restrictPullback]

/-- The restricted transformation inherits the identity law from a compatible square. -/
theorem restrictPullback_id {S : C₁ ⥤ D₁} {P : D₁ ⥤ E} {f : C₁ ⥤ C₁} {F : D₁ ⥤ D₁}
    (d : P ⟶ F ⋙ P) (s : S ⋙ F ⟶ f ⋙ S) (e : f ⟶ 𝟭 _) (b : F ⟶ 𝟭 _)
    (A : C₁) (hs : b.app (S.obj A) = s.app A ≫ S.map (e.app A))
    (hd : d.app (S.obj A) ≫ P.map (b.app (S.obj A)) = 𝟙 _) :
    (restrictPullback d s).app A ≫ (S ⋙ P).map (e.app A) = 𝟙 _ := by
  rw [restrictPullback_app, Category.assoc, Functor.comp_map, ← Functor.map_comp, ← hs, hd]
  rfl

/-- Compatibility with composition descends through squares by naturality of the
second transformation and the composition formula for the comparisons. -/
theorem restrictPullback_comp {S₁ : C₁ ⥤ D₁} {S₂ : C₂ ⥤ D₂} {S₃ : C₃ ⥤ D₃}
    {P₁ : D₁ ⥤ E} {P₂ : D₂ ⥤ E} {P₃ : D₃ ⥤ E}
    {f : C₁ ⥤ C₂} {g : C₂ ⥤ C₃} {h : C₁ ⥤ C₃}
    {F : D₁ ⥤ D₂} {G : D₂ ⥤ D₃} {H : D₁ ⥤ D₃}
    (df : P₁ ⟶ F ⋙ P₂) (dg : P₂ ⟶ G ⋙ P₃) (dh : P₁ ⟶ H ⋙ P₃)
    (sf : S₁ ⋙ F ⟶ f ⋙ S₂) (sg : S₂ ⋙ G ⟶ g ⋙ S₃) (sh : S₁ ⋙ H ⟶ h ⋙ S₃)
    (c : f ⋙ g ⟶ h) (b : F ⋙ G ⟶ H) (A : C₁)
    (hs : b.app (S₁.obj A) ≫ sh.app A = G.map (sf.app A) ≫ sg.app (f.obj A) ≫ S₃.map (c.app A))
    (hd : df.app (S₁.obj A) ≫ dg.app (F.obj (S₁.obj A)) ≫ P₃.map (b.app (S₁.obj A)) =
      dh.app (S₁.obj A)) :
    (restrictPullback df sf).app A ≫ (restrictPullback dg sg).app (f.obj A) ≫
      (S₃ ⋙ P₃).map (c.app A) = (restrictPullback dh sh).app A := by
  have hn := dg.naturality (sf.app A)
  dsimp only [Functor.comp_map] at hn
  simp only [restrictPullback_app, Functor.comp_map, Category.assoc]
  rw [reassoc_of% hn, ← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc,
    ← hs, Functor.map_comp, reassoc_of% hd]

/-- A componentwise composition law identifies successive pullbacks as natural transformations. -/
theorem composite_eq_of_app {P₁ : C₁ ⥤ E} {P₂ : C₂ ⥤ E} {P₃ : C₃ ⥤ E}
    {f : C₁ ⥤ C₂} {g : C₂ ⥤ C₃} {h : C₁ ⥤ C₃}
    (df : P₁ ⟶ f ⋙ P₂) (dg : P₂ ⟶ g ⋙ P₃) (dh : P₁ ⟶ h ⋙ P₃) (c : f ⋙ g ⟶ h)
    (hc : ∀ A, df.app A ≫ dg.app (f.obj A) ≫ P₃.map (c.app A) = dh.app A) :
    (df ≫ Functor.whiskerLeft f dg ≫ (Functor.associator _ _ _).inv) ≫
      Functor.whiskerRight c P₃ = dh := by
  ext A
  simpa using hc A

end Langlands.Geometry.FunctorPullbackComparison
