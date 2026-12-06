import Langlands.CategoryTheory.FunctorialConeTwist

/-!
# Intertwining of twists of transported triangles
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}
  {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)

namespace FunctorialCone

/-- **Intertwining of transported twists.** For a functorial cone `H`, a functor `L : D ⥤ D` with
a natural transformation `η : E ⋙ L ⟶ L ⋙ E`, an isomorphism `δ : E(H X) ⟶ H X'`, a map
`g : X₀ ⟶ X'` and maps `a₀`, `a`, `a'` of the form `L(H Y) ⟶ H Y` at `Y = X₀, X, X'`: if `H g`
intertwines `a₀` with `a'` and `δ` intertwines `η ≫ E(a)` with `a'`, then the transported map of
`g` followed by the inverse of the transported `δ` intertwines the transported maps of `a₀`
and `a`. -/
theorem transportMap_comp_invOrZero_intertwining (H : FunctorialCone α) (E L : D ⥤ D)
    (η : E ⋙ L ⟶ L ⋙ E) {X₀ X X' : C} (δ : E.obj (H.functor.obj X) ⟶ H.functor.obj X')
    [IsIso δ] (g : X₀ ⟶ X') (a₀ : L.obj (H.functor.obj X₀) ⟶ H.functor.obj X₀)
    (a : L.obj (H.functor.obj X) ⟶ H.functor.obj X)
    (a' : L.obj (H.functor.obj X') ⟶ H.functor.obj X')
    (hg : L.map (H.functor.map g) ≫ a' = a₀ ≫ H.functor.map g)
    (hd' : η.app (H.functor.obj X) ≫ E.map a ≫ δ = L.map δ ≫ a') :
    L.map (H.transportMap hd g ≫ invOrZero (H.transportHom hd H hd E δ)) ≫ η.app (Z X) ≫
        E.map (H.transportHom hd H hd L a) =
      H.transportHom hd H hd L a₀ ≫ H.transportMap hd g ≫
        invOrZero (H.transportHom hd H hd E δ) := by
  have h₁ : η.app (Z X) ≫ E.map (H.transportHom hd H hd L a) ≫ H.transportHom hd H hd E δ =
      L.map (H.transportHom hd H hd E δ) ≫ H.transportHom hd H hd L a' := by
    have hn := η.naturality (H.thirdIso (hd X)).hom
    simp only [Functor.comp_map] at hn
    simp only [FunctorialCone.transportHom, Functor.map_comp, Category.assoc]
    rw [← E.map_comp_assoc (H.thirdIso (hd X)).inv, Iso.inv_hom_id, E.map_id, Category.id_comp,
      ← L.map_comp_assoc (H.thirdIso (hd X')).inv, Iso.inv_hom_id, L.map_id, Category.id_comp,
      ← reassoc_of% hn, reassoc_of% hd']
  have h₂ := H.transportHom_naturality hd H hd L g g a₀ a' hg
  have : IsIso (H.transportHom hd H hd E δ) := H.isIso_transportHom hd H hd E δ
  have h₁' : η.app (Z X) ≫ E.map (H.transportHom hd H hd L a) =
      L.map (H.transportHom hd H hd E δ) ≫ H.transportHom hd H hd L a' ≫
        inv (H.transportHom hd H hd E δ) := by
    rw [← reassoc_of% h₁, IsIso.hom_inv_id, Category.comp_id]
  rw [invOrZero_eq, h₁']
  simp only [Functor.map_comp, Category.assoc]
  rw [← L.map_comp_assoc (inv (H.transportHom hd H hd E δ)), IsIso.inv_hom_id, L.map_id,
    Category.id_comp, reassoc_of% h₂]

variable (T : C ⥤ Triangle D) (e₁ : T ⋙ Triangle.π₁ ≅ F) (e₂ : T ⋙ Triangle.π₂ ≅ G)
  (h : Functor.whiskerLeft T Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)
  (hT : ∀ X, T.obj X ∈ distTriang D) (E : D ⥤ D) [E.CommShift ℤ]

/-- **Intertwining of twists.** Let `L : D ⥤ D` be a functor with a natural transformation
`η : E ⋙ L ⟶ L ⋙ E`, let `d : E(T X) ⟶ T X'` be a morphism of triangles whose third component is
an isomorphism, `g : X₀ ⟶ X'` a map, and `a₀`, `a`, `a'` maps `L(H Y) ⟶ H Y` on the third vertices
of the functorial cone `H = ofTriangleFunctor T …` at `Y = X₀, X, X'`. If `a₀` and `a'` are
intertwined by `H g`, and `a` and `a'` by the third component of `d` and `η`, then the twist
`ofTriangleFunctorTwist … d g : Z X₀ ⟶ E(Z X)` intertwines the transported maps of `a₀` and `a`. -/
theorem ofTriangleFunctorTwist_intertwining (L : D ⥤ D) (η : E ⋙ L ⟶ L ⋙ E) {X₀ X X' : C}
    (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X') [IsIso d.hom₃] (g : X₀ ⟶ X')
    (a₀ : L.obj ((ofTriangleFunctor T e₁ e₂ h hT).functor.obj X₀) ⟶
      (ofTriangleFunctor T e₁ e₂ h hT).functor.obj X₀)
    (a : L.obj ((ofTriangleFunctor T e₁ e₂ h hT).functor.obj X) ⟶
      (ofTriangleFunctor T e₁ e₂ h hT).functor.obj X)
    (a' : L.obj ((ofTriangleFunctor T e₁ e₂ h hT).functor.obj X') ⟶
      (ofTriangleFunctor T e₁ e₂ h hT).functor.obj X')
    (hg : L.map ((ofTriangleFunctor T e₁ e₂ h hT).functor.map g) ≫ a' =
      a₀ ≫ (ofTriangleFunctor T e₁ e₂ h hT).functor.map g)
    (hd' : η.app ((ofTriangleFunctor T e₁ e₂ h hT).functor.obj X) ≫ E.map a ≫ d.hom₃ =
      L.map d.hom₃ ≫ a') :
    L.map (ofTriangleFunctorTwist T e₁ e₂ h hT hd E d g) ≫ η.app (Z X) ≫
        E.map ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT)
          hd L a) =
      (ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT) hd L a₀ ≫
        ofTriangleFunctorTwist T e₁ e₂ h hT hd E d g :=
  @transportMap_comp_invOrZero_intertwining C _ D _ _ _ _ _ _ F G α Z v w hd
    (ofTriangleFunctor T e₁ e₂ h hT) E L η X₀ X X' d.hom₃ ‹_› g a₀ a a' hg hd'

end FunctorialCone

end Langlands.CategoryTheory
