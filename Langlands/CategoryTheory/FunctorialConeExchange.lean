import Langlands.CategoryTheory.FunctorialConeOfTriangle

/-!
# Morphisms of triangles of a functorial cone from exchanges
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

variable {C : Type*} [Category* C] {D : Type*} [catD : Category D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}

namespace FunctorialCone

variable (T : C ⥤ Triangle D) (e₁ : T ⋙ Triangle.π₁ ≅ F) (e₂ : T ⋙ Triangle.π₂ ≅ G)
  (h : Functor.whiskerLeft T Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)
  (hT : ∀ X, T.obj X ∈ distTriang D)
  (Ls : D ⥤ D) [Ls.CommShift ℤ] (Lg : C ⥤ C) (Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T)

/-- The morphism of triangles `Ls(triangle P) ⟶ triangle P` of the functorial cone
`ofTriangleFunctor` given by an exchange `Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T` at `P` followed by
`T` of a morphism `c : Lg P ⟶ P`. -/
noncomputable def exchangeTriangle (P : C) (c : Lg.obj P ⟶ P) :
    Ls.mapTriangle.obj ((ofTriangleFunctor T e₁ e₂ h hT).triangle P) ⟶
      (ofTriangleFunctor T e₁ e₂ h hT).triangle P :=
  Ls.mapTriangle.map (ofTriangleFunctorTriangleIso T e₁ e₂ h hT P).hom ≫ Ex.app P ≫ T.map c ≫
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT P).inv

/-- The first component of `exchangeTriangle`, when the first components of the exchange are
`A : F ⋙ Ls ⟶ Lg ⋙ F` under the identifications `e₁`. -/
theorem exchangeTriangle_hom₁ (A : F ⋙ Ls ⟶ Lg ⋙ F)
    (hA : ∀ K, Ls.map (e₁.inv.app K) ≫ (Ex.app K).hom₁ ≫ e₁.hom.app (Lg.obj K) = A.app K)
    (P : C) (c : Lg.obj P ⟶ P) :
    (exchangeTriangle T e₁ e₂ h hT Ls Lg Ex P c).hom₁ =
      CategoryStruct.comp (X := Ls.obj (F.obj P)) (Y := (Lg ⋙ F).obj P) (Z := F.obj P)
        (A.app P) (F.map c) := by
  have hn : (T.map c).hom₁ ≫ e₁.hom.app P = e₁.hom.app (Lg.obj P) ≫ F.map c :=
    e₁.hom.naturality c
  change Ls.map (e₁.inv.app P) ≫ (Ex.app P).hom₁ ≫ (T.map c).hom₁ ≫ e₁.hom.app P = _
  rw [hn, ← hA P]
  exact ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _))).symm

/-- The second component of `exchangeTriangle`, when the second components of the exchange are
`B : G ⋙ Ls ⟶ Lg ⋙ G` under the identifications `e₂`. -/
theorem exchangeTriangle_hom₂ (B : G ⋙ Ls ⟶ Lg ⋙ G)
    (hB : ∀ K, Ls.map (e₂.inv.app K) ≫ (Ex.app K).hom₂ ≫ e₂.hom.app (Lg.obj K) = B.app K)
    (P : C) (c : Lg.obj P ⟶ P) :
    (exchangeTriangle T e₁ e₂ h hT Ls Lg Ex P c).hom₂ =
      CategoryStruct.comp (X := Ls.obj (G.obj P)) (Y := (Lg ⋙ G).obj P) (Z := G.obj P)
        (B.app P) (G.map c) := by
  have hn : (T.map c).hom₂ ≫ e₂.hom.app P = e₂.hom.app (Lg.obj P) ≫ G.map c :=
    e₂.hom.naturality c
  change Ls.map (e₂.inv.app P) ≫ (Ex.app P).hom₂ ≫ (T.map c).hom₂ ≫ e₂.hom.app P = _
  rw [hn, ← hB P]
  exact ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _))).symm

/-- The third component of `exchangeTriangle`. -/
theorem exchangeTriangle_hom₃ (P : C) (c : Lg.obj P ⟶ P) :
    (exchangeTriangle T e₁ e₂ h hT Ls Lg Ex P c).hom₃ = (Ex.app P).hom₃ ≫ (T.map c).hom₃ := by
  change Ls.map (𝟙 _) ≫ (Ex.app P).hom₃ ≫ (T.map c).hom₃ ≫ 𝟙 _ = _
  rw [Ls.map_id, id_comp, comp_id]

section Comp

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [HasShift D ℤ]

/-- The exchange on the third vertex at `P` followed by the map on that vertex induced by `c`. -/
def exchangeAct (T : C ⥤ Triangle D) {Ls : D ⥤ D} [Ls.CommShift ℤ] {Lg : C ⥤ C}
    (E : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T) (P : C) (c : Lg.obj P ⟶ P) :
    Ls.obj (T.obj P).obj₃ ⟶ (T.obj P).obj₃ :=
  (E.app P).hom₃ ≫ (T.map c).hom₃

/-- The composition law of actions `(E.app P).hom₃ ≫ (T.map c).hom₃` defined by exchanges `E` of a
functor `T` to triangles, from the composition law `hc` of the exchanges and the associativity
`ha` of the morphisms `c`. -/
theorem exchange_hom₃_comp (T : C ⥤ Triangle D) {Ls Ls' Lss : D ⥤ D} [Ls.CommShift ℤ]
    [Ls'.CommShift ℤ] [Lss.CommShift ℤ] {Lg Lg' Lgg : C ⥤ C}
    (E : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T) (E' : T ⋙ Ls'.mapTriangle ⟶ Lg' ⋙ T)
    (EE : T ⋙ Lss.mapTriangle ⟶ Lgg ⋙ T) (cs : Lss ⟶ Ls' ⋙ Ls) (cg : Lgg ⟶ Lg' ⋙ Lg) (P : C)
    (c : Lg.obj P ⟶ P) (c' : Lg'.obj P ⟶ P) (cc : Lgg.obj P ⟶ P)
    (hc : (EE.app P).hom₃ ≫ (T.map (cg.app P)).hom₃ =
      cs.app (T.obj P).obj₃ ≫ Ls.map (E'.app P).hom₃ ≫ (E.app (Lg'.obj P)).hom₃)
    (ha : cg.app P ≫ Lg.map c' ≫ c = cc) :
    exchangeAct T EE P cc =
      cs.app (T.obj P).obj₃ ≫ Ls.map (exchangeAct T E' P c') ≫ exchangeAct T E P c := by
  have hn : Ls.map (T.map c').hom₃ ≫ (E.app P).hom₃ =
      (E.app (Lg'.obj P)).hom₃ ≫ (T.map (Lg.map c')).hom₃ :=
    congrArg TriangleMorphism.hom₃ (E.naturality c')
  subst ha
  unfold exchangeAct
  rw [T.map_comp, T.map_comp, comp_hom₃, comp_hom₃, reassoc_of% hc,
    Ls.map_comp, Category.assoc, reassoc_of% hn]

/-- Naturality in the argument of the action induced by an exchange and a natural transformation
`Lp ⋙ Lg ⟶ Lp`. -/
theorem exchangeAct_naturality {B : Type*} [Category* B] (T : C ⥤ Triangle D)
    {Ls : D ⥤ D} [Ls.CommShift ℤ] {Lg : C ⥤ C}
    (E : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T) (Lp : B ⥤ C) (c : Lp ⋙ Lg ⟶ Lp)
    {P P' : B} (b : P ⟶ P') :
    Ls.map (T.map (Lp.map b)).hom₃ ≫ exchangeAct T E (Lp.obj P') (c.app P') =
      exchangeAct T E (Lp.obj P) (c.app P) ≫ (T.map (Lp.map b)).hom₃ := by
  have hE : Ls.map (T.map (Lp.map b)).hom₃ ≫ (E.app (Lp.obj P')).hom₃ =
      (E.app (Lp.obj P)).hom₃ ≫ (T.map (Lg.map (Lp.map b))).hom₃ :=
    congrArg TriangleMorphism.hom₃ (E.naturality (Lp.map b))
  have hc : (T.map (Lg.map (Lp.map b))).hom₃ ≫ (T.map (c.app P')).hom₃ =
      (T.map (c.app P)).hom₃ ≫ (T.map (Lp.map b)).hom₃ := by
    rw [← comp_hom₃, ← comp_hom₃, ← T.map_comp, ← T.map_comp]
    exact congrArg (fun x => (T.map x).hom₃) (c.naturality b)
  unfold exchangeAct
  rw [reassoc_of% hE, hc]
  exact (Category.assoc _ _ _).symm

end Comp

end FunctorialCone

end Langlands.CategoryTheory
