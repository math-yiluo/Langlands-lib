import Langlands.CategoryTheory.DerivedConeExchangeWithUnit

/-!
# Pasting of derived cone exchanges via computation units
-/

noncomputable section

universe w₀ w₁ w₂

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Pretriangulated

namespace Langlands.DerivedCone

private theorem paste_with_units {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A B C₁ D₁ E E' F G₁ H : D} {U V V' W : C}
    {u : A ⟶ B} {x₃ : B ⟶ C₁} {v₃ : C₁ ⟶ D₁} {d₃ : C₁ ⟶ E} {d : D₁ ⟶ F}
    {d₁ : F ⟶ H} {q : E ⟶ H} {l₃ : A ⟶ E'} {r₃ : E' ⟶ E} {m : E' ⟶ G₁} {r : G₁ ⟶ H}
    {c : B ⟶ G.obj V} {c' : A ⟶ G.obj U} {u₀ : U ⟶ V} {x₂ : V ⟶ V'} {d₂ : V' ⟶ W}
    {P : C} {l₂ : U ⟶ P} {r₂ : P ⟶ W} {x₁ : G.obj V' ⟶ D₁}
    {x₁' : G.obj W ⟶ F} {l₁ : G.obj P ⟶ G₁}
    (ht : v₃ ≫ d ≫ d₁ = d₃ ≫ q) (h₃ : u ≫ x₃ ≫ d₃ = l₃ ≫ r₃)
    (hu : r₃ ≫ q = m ≫ r) (hs : u ≫ c = c' ≫ G.map u₀)
    (hn : x₁ ≫ d = G.map d₂ ≫ x₁') (h₂ : u₀ ≫ x₂ ≫ d₂ = l₂ ≫ r₂)
    (h₁ : G.map r₂ ≫ x₁' ≫ d₁ = l₁ ≫ r)
    (h : l₃ ≫ m = c' ≫ G.map l₂ ≫ l₁) :
    u ≫ (x₃ ≫ v₃) ≫ d ≫ d₁ = u ≫ (c ≫ G.map x₂ ≫ x₁) ≫ d ≫ d₁ := by
  simp only [Category.assoc]
  rw [ht, reassoc_of% h₃, hu, reassoc_of% h, reassoc_of% hs, reassoc_of% hn,
    ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, h₂, G.map_comp_assoc, h₁]

private theorem paste_localized_cone_maps {A A' B D : Type*} [Category* A] [Category* A']
    [Category* B] [Category* D] (Q' : A ⥤ A') (L : A' ⥤ D) (Q : B ⥤ D)
    (s : A ⥤ B) (γ : Q' ⋙ L ⟶ s ⋙ Q)
    {U V : A} (f : U ⟶ V) {X : D} {Y : A'} {U₃ V₃ W : B}
    {f₃ : U₃ ⟶ V₃} {g : V₃ ⟶ W} {h : U₃ ⟶ s.obj U} {f₁ : s.obj V ⟶ W}
    (γ₃ : X ⟶ Q.obj U₃) (γ₂ : Y ⟶ Q'.obj U) (c : X ⟶ L.obj Y)
    (hγ : c ≫ L.map γ₂ ≫ γ.app U = γ₃ ≫ Q.map h)
    (hf : f₃ ≫ g = h ≫ s.map f ≫ f₁) :
    (γ₃ ≫ Q.map f₃) ≫ Q.map g =
      c ≫ L.map (γ₂ ≫ Q'.map f) ≫ γ.app V ≫ Q.map f₁ := by
  have hn : L.map (Q'.map f) ≫ γ.app V = γ.app U ≫ Q.map (s.map f) := γ.naturality f
  simp only [L.map_comp, Category.assoc, reassoc_of% hn, reassoc_of% hγ, ← Q.map_comp, hf]

section Composition

variable {C₀ D₀ C₁ D₁ C₂ D₂ : Type*} [Category* C₀] [Category* D₀] [Category* C₁]
  [Category* D₁] [Category* C₂] [Category* D₂] [Abelian C₀] [Abelian D₀] [Abelian C₁]
  [Abelian D₁] [Abelian C₂] [Abelian D₂]
  {F₀ G₀ : C₀ ⥤ D₀} [F₀.Additive] [G₀.Additive] (τ₀ : F₀ ⟶ G₀)
  {F₁ G₁ : C₁ ⥤ D₁} [F₁.Additive] [G₁.Additive] (τ₁ : F₁ ⟶ G₁)
  {F₂ G₂ : C₂ ⥤ D₂} [F₂.Additive] [G₂.Additive] (τ₂ : F₂ ⟶ G₂)
  (t₂ : C₀ ⥤ C₁) [t₂.Additive] (s₂ : D₀ ⥤ D₁) [s₂.Additive]
  (a₂ : F₀ ⋙ s₂ ⟶ t₂ ⋙ F₁) (b₂ : G₀ ⋙ s₂ ⟶ t₂ ⋙ G₁)
  (comm₂ : Functor.whiskerRight τ₀ s₂ ≫ b₂ = a₂ ≫ Functor.whiskerLeft t₂ τ₁)
  (t₁ : C₁ ⥤ C₂) [t₁.Additive] (s₁ : D₁ ⥤ D₂) [s₁.Additive]
  (a₁ : F₁ ⋙ s₁ ⟶ t₁ ⋙ F₂) (b₁ : G₁ ⋙ s₁ ⟶ t₁ ⋙ G₂)
  (comm₁ : Functor.whiskerRight τ₁ s₁ ≫ b₁ = a₁ ≫ Functor.whiskerLeft t₁ τ₂)
  (t₃ : C₀ ⥤ C₂) [t₃.Additive] (s₃ : D₀ ⥤ D₂) [s₃.Additive]
  (a₃ : F₀ ⋙ s₃ ⟶ t₃ ⋙ F₂) (b₃ : G₀ ⋙ s₃ ⟶ t₃ ⋙ G₂)
  (comm₃ : Functor.whiskerRight τ₀ s₃ ≫ b₃ = a₃ ≫ Functor.whiskerLeft t₃ τ₂)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (us : s₃ ⟶ s₂ ⋙ s₁)

variable [HasDerivedCategory C₀] [HasDerivedCategory D₀] [HasDerivedCategory C₁]
  [HasDerivedCategory D₁] [HasDerivedCategory C₂] [HasDerivedCategory D₂]
  [IsGrothendieckAbelian.{w₀} C₀] [IsGrothendieckAbelian.{w₁} C₁]
  [IsGrothendieckAbelian.{w₂} C₂]
  {Lt₂ : DerivedCategory C₀ ⥤ DerivedCategory C₁}
  (γt₂ : DerivedCategory.Q ⋙ Lt₂ ≅
    t₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls₂ : DerivedCategory D₀ ⥤ DerivedCategory D₁} [Ls₂.CommShift ℤ]
  (γs₂ : DerivedCategory.Q ⋙ Ls₂ ≅
    s₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs₂.hom ℤ]
  {Lt₁ : DerivedCategory C₁ ⥤ DerivedCategory C₂}
  (γt₁ : DerivedCategory.Q ⋙ Lt₁ ≅
    t₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls₁ : DerivedCategory D₁ ⥤ DerivedCategory D₂} [Ls₁.CommShift ℤ]
  (γs₁ : DerivedCategory.Q ⋙ Ls₁ ≅
    s₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs₁.hom ℤ]
  {Lt₃ : DerivedCategory C₀ ⥤ DerivedCategory C₂}
  (γt₃ : DerivedCategory.Q ⋙ Lt₃ ≅
    t₃.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls₃ : DerivedCategory D₀ ⥤ DerivedCategory D₂} [Ls₃.CommShift ℤ]
  (γs₃ : DerivedCategory.Q ⋙ Ls₃ ≅
    s₃.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs₃.hom ℤ]
  (cLt : Lt₃ ⟶ Lt₂ ⋙ Lt₁) (cLs : Ls₃ ⟶ Ls₂ ⋙ Ls₁)

/-- Compatible pasting of squares on complexes gives pasting of their derived exchanges on
third vertices. The derived comparisons of source and target functors must be computed by
`ut` and `us` on complexes. -/
theorem derivedConeTriangleExchangeWithUnit_comp_hom₃
    (ha : ∀ M, a₃.app M ≫ F₂.map (ut.app M) =
      us.app (F₀.obj M) ≫ s₁.map (a₂.app M) ≫ a₁.app (t₂.obj M))
    (hb : ∀ M, b₃.app M ≫ G₂.map (ut.app M) =
      us.app (G₀.obj M) ≫ s₁.map (b₂.app M) ≫ b₁.app (t₂.obj M))
    (hγt : ∀ K : CochainComplex C₀ ℤ, cLt.app (DerivedCategory.Q.obj K) ≫
        Lt₁.map (γt₂.hom.app K) ≫
          γt₁.hom.app ((t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      γt₃.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app K))
    (hγs : ∀ K : CochainComplex D₀ ℤ, cLs.app (DerivedCategory.Q.obj K) ≫
        Ls₁.map (γs₂.hom.app K) ≫
          γs₁.hom.app ((s₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      γs₃.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex us (ComplexShape.up ℤ)).app K))
    (X : DerivedCategory C₀) :
    ((derivedConeTriangleExchangeWithUnit τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ γt₃ γs₃).app X).hom₃ ≫
        ((derivedConeTriangle τ₂).map (cLt.app X)).hom₃ =
      cLs.app ((derivedConeTriangle τ₀).obj X).obj₃ ≫
        Ls₁.map ((derivedConeTriangleExchangeWithUnit τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ γt₂ γs₂).app X).hom₃ ≫
        ((derivedConeTriangleExchangeWithUnit τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁ γt₁ γs₁).app (Lt₂.obj X)).hom₃ := by
  let E₁ := derivedConeTriangleExchangeWithUnit τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁ γt₁ γs₁
  let E₂ := derivedConeTriangleExchangeWithUnit τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ γt₂ γs₂
  let E₃ := derivedConeTriangleExchangeWithUnit τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ γt₃ γs₃
  have key (I : CochainComplex C₀ ℤ) [I.IsKInjective] :
      (E₃.app (DerivedCategory.Q.obj I)).hom₃ ≫
          ((derivedConeTriangle τ₂).map (cLt.app (DerivedCategory.Q.obj I))).hom₃ =
        cLs.app ((derivedConeTriangle τ₀).obj (DerivedCategory.Q.obj I)).obj₃ ≫
          Ls₁.map (E₂.app (DerivedCategory.Q.obj I)).hom₃ ≫
          (E₁.app (Lt₂.obj (DerivedCategory.Q.obj I))).hom₃ := by
    let I₂ := (t₂.mapHomologicalComplex (.up ℤ)).obj I
    let T₂ := derivedConeTriangle τ₂ ⋙ Triangle.π₃
    let U₀ := (derivedConeTriangleUnit τ₀).app I
    have hU₀ : IsIso U₀ := by
      change IsIso ((derivedConeTriangleUnit τ₀).app I)
      rw [derivedConeTriangleUnit_app_of_isKInjective]
      exact Iso.isIso_hom ((derivedConeTriangleFac τ₀).symm.app (CochainComplex.KInjectives.mk I))
    let e := T₂.mapIso (Lt₁.mapIso (γt₂.app I)) ≪≫ T₂.mapIso (γt₁.app I₂)
    have he : e.hom = T₂.map (Lt₁.map (γt₂.hom.app I)) ≫ T₂.map (γt₁.hom.app I₂) := rfl
    have hpre : IsIso (Ls₃.map U₀.hom₃) :=
      Iso.isIso_hom (Ls₃.mapIso (Triangle.π₃.mapIso (asIso U₀)))
    refine (cancel_epi (Ls₃.map U₀.hom₃)).1 ((cancel_mono e.hom).1 ?_)
    rw [he]
    have ht := congrArg T₂.map (hγt I)
    simp only [Functor.map_comp] at ht
    have h₃ := congrArg TriangleMorphism.hom₃
      (derivedConeTriangleExchangeWithUnit_comp_unit_app τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ γt₃ γs₃ I)
    have h₂ := congrArg TriangleMorphism.hom₃
      (derivedConeTriangleExchangeWithUnit_comp_unit_app τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ γt₂ γs₂ I)
    have h₁ := congrArg TriangleMorphism.hom₃
      (derivedConeTriangleExchangeWithUnit_comp_unit_app τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁ γt₁ γs₁ I₂)
    have hu := congrArg TriangleMorphism.hom₃ ((derivedConeTriangleUnit τ₂).naturality
      ((NatTrans.mapHomologicalComplex ut (.up ℤ)).app I))
    have hn := congrArg TriangleMorphism.hom₃ (E₁.naturality (γt₂.hom.app I))
    simp only [comp_hom₃, Functor.comp_map] at h₁ h₂ h₃ hu hn
    have hc := mappingConeTriangleExchange_comp_hom₃ τ₀ τ₁ τ₂ t₂ s₂ a₂ b₂ comm₂ t₁ s₁ a₁ b₁ comm₁
      t₃ s₃ a₃ b₃ comm₃ ut us ha hb I
    have hh := paste_localized_cone_maps DerivedCategory.Q Ls₁ DerivedCategory.Q
      (s₁.mapHomologicalComplex (.up ℤ)) γs₁.hom
      ((mappingConeTriangleExchange τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂).app I).hom₃
      (γs₃.hom.app _) (γs₂.hom.app _) (cLs.app _) (hγs _) hc
    have h := paste_with_units Ls₁ ht h₃ hu.symm (cLs.naturality U₀.hom₃) hn.symm h₂ h₁
      (by
        rw [localizedConeTriangleExchange_hom₃, localizedConeTriangleExchange_hom₃,
          localizedConeTriangleExchange_hom₃]
        exact hh)
    exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  have h := natTrans_ext_kInjective
    (φ := Functor.whiskerRight E₃ Triangle.π₃ ≫
      Functor.whiskerRight (Functor.whiskerRight cLt (derivedConeTriangle τ₂)) Triangle.π₃)
    (ψ := (Functor.whiskerLeft (derivedConeTriangle τ₀ ⋙ Triangle.π₃) cLs ≫
      Functor.whiskerRight (Functor.whiskerRight E₂ Triangle.π₃) Ls₁ ≫
      Functor.whiskerLeft Lt₂ (Functor.whiskerRight E₁ Triangle.π₃) :
        (derivedConeTriangle τ₀ ⋙ Ls₃.mapTriangle) ⋙ Triangle.π₃ ⟶
          ((Lt₂ ⋙ Lt₁) ⋙ derivedConeTriangle τ₂) ⋙ Triangle.π₃)) (fun I _ => key I)
  exact congr_app h X

end Composition

end Langlands.DerivedCone
