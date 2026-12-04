import Langlands.CategoryTheory.FunctorialConeExchange

/-!
# Morphisms of triangles between two functorial cones from exchanges

`FunctorialCone.exchangeTriangle` (module `Langlands.CategoryTheory.FunctorialConeExchange`) turns
an exchange `T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T` of one functor to triangles into morphisms of the
triangles of the functorial cone `ofTriangleFunctor`. This module does the same for an exchange
`T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T'` between two functors to triangles, on possibly different
categories, as for the pullback of cone triangles along a morphism of schemes.
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

variable {C : Type*} [Category* C] {D : Type*} [catD : Category D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}
  {C' : Type*} [Category* C'] {D' : Type*} [catD' : Category D'] [Preadditive D']
  [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {F' G' : C' ⥤ D'} {α' : F' ⟶ G'}

namespace FunctorialCone

variable (T : C ⥤ Triangle D) (e₁ : T ⋙ Triangle.π₁ ≅ F) (e₂ : T ⋙ Triangle.π₂ ≅ G)
  (h : Functor.whiskerLeft T Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)
  (hT : ∀ X, T.obj X ∈ distTriang D)
  (T' : C' ⥤ Triangle D') (e₁' : T' ⋙ Triangle.π₁ ≅ F') (e₂' : T' ⋙ Triangle.π₂ ≅ G')
  (h' : Functor.whiskerLeft T' Triangle.π₁Toπ₂ ≫ e₂'.hom = e₁'.hom ≫ α')
  (hT' : ∀ X, T'.obj X ∈ distTriang D')
  (Ls : D ⥤ D') [Ls.CommShift ℤ] (Lg : C ⥤ C') (Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T')

/-- The morphism of triangles `Ls(triangle P) ⟶ triangle' (Lg P)` between the functorial cones
`ofTriangleFunctor` of `T` and `T'` given by an exchange `Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T'`. -/
noncomputable def mapExchangeTriangle (P : C) :
    Ls.mapTriangle.obj ((ofTriangleFunctor T e₁ e₂ h hT).triangle P) ⟶
      (ofTriangleFunctor T' e₁' e₂' h' hT').triangle (Lg.obj P) :=
  Ls.mapTriangle.map (ofTriangleFunctorTriangleIso T e₁ e₂ h hT P).hom ≫ Ex.app P ≫
    (ofTriangleFunctorTriangleIso T' e₁' e₂' h' hT' (Lg.obj P)).inv

/-- The first component of `mapExchangeTriangle`, when the first components of the exchange are
`A : F ⋙ Ls ⟶ Lg ⋙ F'` under the identifications `e₁` and `e₁'`. -/
theorem mapExchangeTriangle_hom₁ (A : F ⋙ Ls ⟶ Lg ⋙ F')
    (hA : ∀ K, Ls.map (e₁.inv.app K) ≫ (Ex.app K).hom₁ ≫ e₁'.hom.app (Lg.obj K) = A.app K)
    (P : C) :
    (mapExchangeTriangle T e₁ e₂ h hT T' e₁' e₂' h' hT' Ls Lg Ex P).hom₁ = A.app P := by
  change Ls.map (e₁.inv.app P) ≫ (Ex.app P).hom₁ ≫ e₁'.hom.app (Lg.obj P) = _
  exact hA P

/-- The second component of `mapExchangeTriangle`, when the second components of the exchange
are `B : G ⋙ Ls ⟶ Lg ⋙ G'` under the identifications `e₂` and `e₂'`. -/
theorem mapExchangeTriangle_hom₂ (B : G ⋙ Ls ⟶ Lg ⋙ G')
    (hB : ∀ K, Ls.map (e₂.inv.app K) ≫ (Ex.app K).hom₂ ≫ e₂'.hom.app (Lg.obj K) = B.app K)
    (P : C) :
    (mapExchangeTriangle T e₁ e₂ h hT T' e₁' e₂' h' hT' Ls Lg Ex P).hom₂ = B.app P := by
  change Ls.map (e₂.inv.app P) ≫ (Ex.app P).hom₂ ≫ e₂'.hom.app (Lg.obj P) = _
  exact hB P

/-- The third component of `mapExchangeTriangle` is that of the exchange. -/
theorem mapExchangeTriangle_hom₃ (P : C) :
    (mapExchangeTriangle T e₁ e₂ h hT T' e₁' e₂' h' hT' Ls Lg Ex P).hom₃ = (Ex.app P).hom₃ := by
  change Ls.map (𝟙 _) ≫ (Ex.app P).hom₃ ≫ 𝟙 _ = _
  rw [Ls.map_id, id_comp, comp_id]

end FunctorialCone

end Langlands.CategoryTheory
