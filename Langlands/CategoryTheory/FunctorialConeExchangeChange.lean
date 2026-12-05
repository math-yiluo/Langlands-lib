import Langlands.CategoryTheory.FunctorialConeExchange

/-!
# Morphisms of triangles between two functorial cones from exchanges
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

namespace FunctorialCone

section TwoCones

variable {C₀ : Type*} [Category* C₀] {C₁ : Type*} [Category* C₁]
  {D₀ : Type*} [catD₀ : Category D₀] [Preadditive D₀] [HasZeroObject D₀] [HasShift D₀ ℤ]
  [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀]
  {D₁ : Type*} [catD₁ : Category D₁] [Preadditive D₁] [HasZeroObject D₁] [HasShift D₁ ℤ]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
  {F₀ G₀ : C₀ ⥤ D₀} {α₀ : F₀ ⟶ G₀} {F₁ G₁ : C₁ ⥤ D₁} {α₁ : F₁ ⟶ G₁}
  (T₀ : C₀ ⥤ Triangle D₀) (e₀₁ : T₀ ⋙ Triangle.π₁ ≅ F₀) (e₀₂ : T₀ ⋙ Triangle.π₂ ≅ G₀)
  (h₀ : Functor.whiskerLeft T₀ Triangle.π₁Toπ₂ ≫ e₀₂.hom = e₀₁.hom ≫ α₀)
  (hT₀ : ∀ X, T₀.obj X ∈ distTriang D₀)
  (T₁ : C₁ ⥤ Triangle D₁) (e₁₁ : T₁ ⋙ Triangle.π₁ ≅ F₁) (e₁₂ : T₁ ⋙ Triangle.π₂ ≅ G₁)
  (h₁ : Functor.whiskerLeft T₁ Triangle.π₁Toπ₂ ≫ e₁₂.hom = e₁₁.hom ≫ α₁)
  (hT₁ : ∀ X, T₁.obj X ∈ distTriang D₁)
  (Ls : D₀ ⥤ D₁) [Ls.CommShift ℤ] (Lg : C₀ ⥤ C₁) (Ex : T₀ ⋙ Ls.mapTriangle ⟶ Lg ⋙ T₁)

/-- The morphism of triangles `Ls(triangle P) ⟶ triangle P'` between the functorial cones
`ofTriangleFunctor` of `T₀` and of `T₁` given by an exchange `Ex : T₀ ⋙ Ls.mapTriangle ⟶ Lg ⋙ T₁`
at `P` followed by `T₁` of a morphism `c : Lg P ⟶ P'`. -/
noncomputable def exchangeTriangle₂ (P : C₀) (P' : C₁) (c : Lg.obj P ⟶ P') :
    Ls.mapTriangle.obj ((ofTriangleFunctor T₀ e₀₁ e₀₂ h₀ hT₀).triangle P) ⟶
      (ofTriangleFunctor T₁ e₁₁ e₁₂ h₁ hT₁).triangle P' :=
  Ls.mapTriangle.map (ofTriangleFunctorTriangleIso T₀ e₀₁ e₀₂ h₀ hT₀ P).hom ≫ Ex.app P ≫
    T₁.map c ≫ (ofTriangleFunctorTriangleIso T₁ e₁₁ e₁₂ h₁ hT₁ P').inv

/-- The first component of `exchangeTriangle₂`, when the first components of the exchange are
`A : F₀ ⋙ Ls ⟶ Lg ⋙ F₁` under the identifications `e₀₁` and `e₁₁`. -/
theorem exchangeTriangle₂_hom₁ (A : F₀ ⋙ Ls ⟶ Lg ⋙ F₁)
    (hA : ∀ K, Ls.map (e₀₁.inv.app K) ≫ (Ex.app K).hom₁ ≫ e₁₁.hom.app (Lg.obj K) = A.app K)
    (P : C₀) (P' : C₁) (c : Lg.obj P ⟶ P') :
    (exchangeTriangle₂ T₀ e₀₁ e₀₂ h₀ hT₀ T₁ e₁₁ e₁₂ h₁ hT₁ Ls Lg Ex P P' c).hom₁ =
      CategoryStruct.comp (X := Ls.obj (F₀.obj P)) (Y := (Lg ⋙ F₁).obj P) (Z := F₁.obj P')
        (A.app P) (F₁.map c) := by
  have hn : (T₁.map c).hom₁ ≫ e₁₁.hom.app P' = e₁₁.hom.app (Lg.obj P) ≫ F₁.map c :=
    e₁₁.hom.naturality c
  change Ls.map (e₀₁.inv.app P) ≫ (Ex.app P).hom₁ ≫ (T₁.map c).hom₁ ≫ e₁₁.hom.app P' = _
  rw [hn, ← hA P]
  exact ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _))).symm

/-- The second component of `exchangeTriangle₂`, when the second components of the exchange are
`B : G₀ ⋙ Ls ⟶ Lg ⋙ G₁` under the identifications `e₀₂` and `e₁₂`. -/
theorem exchangeTriangle₂_hom₂ (B : G₀ ⋙ Ls ⟶ Lg ⋙ G₁)
    (hB : ∀ K, Ls.map (e₀₂.inv.app K) ≫ (Ex.app K).hom₂ ≫ e₁₂.hom.app (Lg.obj K) = B.app K)
    (P : C₀) (P' : C₁) (c : Lg.obj P ⟶ P') :
    (exchangeTriangle₂ T₀ e₀₁ e₀₂ h₀ hT₀ T₁ e₁₁ e₁₂ h₁ hT₁ Ls Lg Ex P P' c).hom₂ =
      CategoryStruct.comp (X := Ls.obj (G₀.obj P)) (Y := (Lg ⋙ G₁).obj P) (Z := G₁.obj P')
        (B.app P) (G₁.map c) := by
  have hn : (T₁.map c).hom₂ ≫ e₁₂.hom.app P' = e₁₂.hom.app (Lg.obj P) ≫ G₁.map c :=
    e₁₂.hom.naturality c
  change Ls.map (e₀₂.inv.app P) ≫ (Ex.app P).hom₂ ≫ (T₁.map c).hom₂ ≫ e₁₂.hom.app P' = _
  rw [hn, ← hB P]
  exact ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _))).symm

/-- The third component of `exchangeTriangle₂`. -/
theorem exchangeTriangle₂_hom₃ (P : C₀) (P' : C₁) (c : Lg.obj P ⟶ P') :
    (exchangeTriangle₂ T₀ e₀₁ e₀₂ h₀ hT₀ T₁ e₁₁ e₁₂ h₁ hT₁ Ls Lg Ex P P' c).hom₃ =
      (Ex.app P).hom₃ ≫ (T₁.map c).hom₃ := by
  change Ls.map (𝟙 _) ≫ (Ex.app P).hom₃ ≫ (T₁.map c).hom₃ ≫ 𝟙 _ = _
  rw [Ls.map_id, id_comp, comp_id]

end TwoCones

section Comp

variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  {D₀ D₁ D₂ : Type*} [Category* D₀] [Category* D₁] [Category* D₂]
  [HasShift D₀ ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]

/-- The exchange `E : T₀ ⋙ Ls.mapTriangle ⟶ Lg ⋙ T₁` on the third vertex at `P` followed by the map
on the third vertices induced by `c : Lg P ⟶ P'`. -/
def exchangeAct₂ (T₀ : C₀ ⥤ Triangle D₀) (T₁ : C₁ ⥤ Triangle D₁) {Ls : D₀ ⥤ D₁}
    [Ls.CommShift ℤ] {Lg : C₀ ⥤ C₁} (E : T₀ ⋙ Ls.mapTriangle ⟶ Lg ⋙ T₁) (P : C₀) {P' : C₁}
    (c : Lg.obj P ⟶ P') : Ls.obj (T₀.obj P).obj₃ ⟶ (T₁.obj P').obj₃ :=
  (E.app P).hom₃ ≫ (T₁.map c).hom₃

/-- **Composition law of the maps of third vertices defined by exchanges** between three functors
to triangles: if the exchange `E₀₂` along the composite is the composite of `E₀₁` and `E₁₂` on
third vertices, through `cs : L₀₂ ⟶ L₀₁ ⋙ L₁₂` and `cg : M₀₂ ⟶ M₀₁ ⋙ M₁₂` (`hc`), and the
morphisms `c` are associative (`ha`), then the maps of third vertices compose. -/
theorem exchangeAct₂_comp (T₀ : C₀ ⥤ Triangle D₀) (T₁ : C₁ ⥤ Triangle D₁)
    (T₂ : C₂ ⥤ Triangle D₂) {L₀₁ : D₀ ⥤ D₁} {L₁₂ : D₁ ⥤ D₂} {L₀₂ : D₀ ⥤ D₂}
    [L₀₁.CommShift ℤ] [L₁₂.CommShift ℤ] [L₀₂.CommShift ℤ]
    {M₀₁ : C₀ ⥤ C₁} {M₁₂ : C₁ ⥤ C₂} {M₀₂ : C₀ ⥤ C₂}
    (E₀₁ : T₀ ⋙ L₀₁.mapTriangle ⟶ M₀₁ ⋙ T₁) (E₁₂ : T₁ ⋙ L₁₂.mapTriangle ⟶ M₁₂ ⋙ T₂)
    (E₀₂ : T₀ ⋙ L₀₂.mapTriangle ⟶ M₀₂ ⋙ T₂) (cs : L₀₂ ⟶ L₀₁ ⋙ L₁₂) (cg : M₀₂ ⟶ M₀₁ ⋙ M₁₂)
    (P₀ : C₀) {P₁ : C₁} {P₂ : C₂} (c₀₁ : M₀₁.obj P₀ ⟶ P₁) (c₁₂ : M₁₂.obj P₁ ⟶ P₂)
    (c₀₂ : M₀₂.obj P₀ ⟶ P₂)
    (hc : (E₀₂.app P₀).hom₃ ≫ (T₂.map (cg.app P₀)).hom₃ =
      cs.app (T₀.obj P₀).obj₃ ≫ L₁₂.map (E₀₁.app P₀).hom₃ ≫ (E₁₂.app (M₀₁.obj P₀)).hom₃)
    (ha : cg.app P₀ ≫ M₁₂.map c₀₁ ≫ c₁₂ = c₀₂) :
    exchangeAct₂ T₀ T₂ E₀₂ P₀ c₀₂ =
      cs.app (T₀.obj P₀).obj₃ ≫ L₁₂.map (exchangeAct₂ T₀ T₁ E₀₁ P₀ c₀₁) ≫
        exchangeAct₂ T₁ T₂ E₁₂ P₁ c₁₂ := by
  have hn : L₁₂.map (T₁.map c₀₁).hom₃ ≫ (E₁₂.app P₁).hom₃ =
      (E₁₂.app (M₀₁.obj P₀)).hom₃ ≫ (T₂.map (M₁₂.map c₀₁)).hom₃ :=
    congrArg TriangleMorphism.hom₃ (E₁₂.naturality c₀₁)
  subst ha
  unfold exchangeAct₂
  rw [T₂.map_comp, T₂.map_comp, comp_hom₃, comp_hom₃, reassoc_of% hc,
    L₁₂.map_comp, Category.assoc, reassoc_of% hn]

/-- Naturality of the maps of third vertices defined by an exchange, when the source varies
through a functor `Lp₀` and the target through a functor `Lp₁`, related by a natural
transformation `c : Lp₀ ⋙ Lg ⟶ Lp₁`. -/
theorem exchangeAct₂_naturality {B : Type*} [Category* B] (T₀ : C₀ ⥤ Triangle D₀)
    (T₁ : C₁ ⥤ Triangle D₁) {Ls : D₀ ⥤ D₁} [Ls.CommShift ℤ] {Lg : C₀ ⥤ C₁}
    (E : T₀ ⋙ Ls.mapTriangle ⟶ Lg ⋙ T₁) (Lp₀ : B ⥤ C₀) (Lp₁ : B ⥤ C₁) (c : Lp₀ ⋙ Lg ⟶ Lp₁)
    {P P' : B} (b : P ⟶ P') :
    Ls.map (T₀.map (Lp₀.map b)).hom₃ ≫ exchangeAct₂ T₀ T₁ E (Lp₀.obj P') (c.app P') =
      exchangeAct₂ T₀ T₁ E (Lp₀.obj P) (c.app P) ≫ (T₁.map (Lp₁.map b)).hom₃ := by
  have hE : Ls.map (T₀.map (Lp₀.map b)).hom₃ ≫ (E.app (Lp₀.obj P')).hom₃ =
      (E.app (Lp₀.obj P)).hom₃ ≫ (T₁.map (Lg.map (Lp₀.map b))).hom₃ :=
    congrArg TriangleMorphism.hom₃ (E.naturality (Lp₀.map b))
  have hc : (T₁.map (Lg.map (Lp₀.map b))).hom₃ ≫ (T₁.map (c.app P')).hom₃ =
      (T₁.map (c.app P)).hom₃ ≫ (T₁.map (Lp₁.map b)).hom₃ := by
    rw [← comp_hom₃, ← comp_hom₃, ← T₁.map_comp, ← T₁.map_comp]
    exact congrArg (fun x => (T₁.map x).hom₃) (c.naturality b)
  unfold exchangeAct₂
  rw [reassoc_of% hE, hc]
  exact (Category.assoc _ _ _).symm

end Comp

end FunctorialCone

end Langlands.CategoryTheory
