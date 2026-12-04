import Langlands.CategoryTheory.FunctorialConeOfTriangle

/-!
# Transport of intertwining relations through a commutation isomorphism

For functorial cones `H`, `H'` and families of distinguished triangles on the same morphisms,
an intertwining relation `E'(c) ≫ E'(H' g) ≫ a' = q ≫ T(a) ≫ c ≫ H' g` between maps of the
third vertices of the functorial cones, through a natural isomorphism `q : T ⋙ E' ≅ E ⋙ T`,
holds for the transported maps as well (`FunctorialCone.transportHom_intertwining`). The
statement keeps the images under `E'` of the two factors separate. The instance arguments of the
categories are implicit binders, so that an application takes them from the given cones and
functors.
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

namespace FunctorialCone

/-- **Transport of an intertwining relation.** If maps `a : E(H X) ⟶ H X`,
`c : T(H X) ⟶ H' X'`, `g : X' ⟶ Y'` and `a' : E'(H' Y') ⟶ H' Y'` of functorial cones satisfy
`E'(c) ≫ E'(H' g) ≫ a' = q ≫ T(a) ≫ c ≫ H' g` for a natural isomorphism
`q : T ⋙ E' ≅ E ⋙ T`, then their transports to families of distinguished triangles satisfy the
same relation. -/
theorem transportHom_intertwining {C D C' D' : Type*} {_ : Category C} {_ : Category D}
    {_ : Preadditive D} {_ : HasZeroObject D} {_ : HasShift D ℤ}
    {_ : ∀ n : ℤ, (shiftFunctor D n).Additive} {_ : Pretriangulated D}
    {_ : Category C'} {_ : Category D'} {_ : Preadditive D'} {_ : HasZeroObject D'}
    {_ : HasShift D' ℤ} {_ : ∀ n : ℤ, (shiftFunctor D' n).Additive} {_ : Pretriangulated D'}
    {F G : C ⥤ D} {α : F ⟶ G} (H : FunctorialCone α)
    {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
    (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)
    {F' G' : C' ⥤ D'} {α' : F' ⟶ G'} (H' : FunctorialCone α')
    {Z' : C' → D'} {v' : ∀ X, G'.obj X ⟶ Z' X} {w' : ∀ X, Z' X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
    (hd' : ∀ X, Triangle.mk (α'.app X) (v' X) (w' X) ∈ distTriang D')
    (E : D ⥤ D) (T : D ⥤ D') (E' : D' ⥤ D') (q : T ⋙ E' ≅ E ⋙ T) {X : C} {X' Y' : C'}
    (a : E.obj (H.functor.obj X) ⟶ H.functor.obj X)
    (c : T.obj (H.functor.obj X) ⟶ H'.functor.obj X') (g : X' ⟶ Y')
    (a' : E'.obj (H'.functor.obj Y') ⟶ H'.functor.obj Y')
    (h : E'.map c ≫ E'.map (H'.functor.map g) ≫ a' =
      q.hom.app (H.functor.obj X) ≫ T.map a ≫ c ≫ H'.functor.map g) :
    E'.map (H.transportHom hd H' hd' T c) ≫ E'.map (H'.transportMap hd' g) ≫
        H'.transportHom hd' H' hd' E' a' =
      q.hom.app (Z X) ≫ T.map (H.transportHom hd H hd E a) ≫ H.transportHom hd H' hd' T c ≫
        H'.transportMap hd' g := by
  have key := H.map_transportHom_comp_transportHom_comp_transportMap hd H' hd' E T E' q.inv a c g
    a' (by rw [Functor.map_comp, assoc, h, Iso.inv_hom_id_app_assoc])
  rw [key, Iso.hom_inv_id_app_assoc, Functor.map_comp, assoc]

/-- **Transport of an intertwining relation, for functorial cones of triangle functors.** The
version of `transportHom_intertwining` for the functorial cones `ofTriangleFunctor Tri …` and
`ofTriangleFunctor Tri' …` of functors to triangles, with the map `c` the third component of an
exchange `ex : Tri ⋙ T.mapTriangle ⟶ LT ⋙ Tri'` and the maps of the target cone written as third
components of `Tri'.map`. -/
theorem transportHom_intertwining_ofTriangleFunctor {C D C' D' : Type*} {_ : Category C}
    {_ : Category D} {_ : Preadditive D} {_ : HasZeroObject D} {_ : HasShift D ℤ}
    {_ : ∀ n : ℤ, (shiftFunctor D n).Additive} {_ : Pretriangulated D}
    {_ : Category C'} {_ : Category D'} {_ : Preadditive D'} {_ : HasZeroObject D'}
    {_ : HasShift D' ℤ} {_ : ∀ n : ℤ, (shiftFunctor D' n).Additive} {_ : Pretriangulated D'}
    {F G : C ⥤ D} {α : F ⟶ G} (Tri : C ⥤ Triangle D) (e₁ : Tri ⋙ Triangle.π₁ ≅ F)
    (e₂ : Tri ⋙ Triangle.π₂ ≅ G) (hm : Functor.whiskerLeft Tri Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)
    (hT : ∀ X, Tri.obj X ∈ distTriang D)
    {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
    (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)
    {F' G' : C' ⥤ D'} {α' : F' ⟶ G'} (Tri' : C' ⥤ Triangle D') (e₁' : Tri' ⋙ Triangle.π₁ ≅ F')
    (e₂' : Tri' ⋙ Triangle.π₂ ≅ G')
    (hm' : Functor.whiskerLeft Tri' Triangle.π₁Toπ₂ ≫ e₂'.hom = e₁'.hom ≫ α')
    (hT' : ∀ X, Tri'.obj X ∈ distTriang D')
    {Z' : C' → D'} {v' : ∀ X, G'.obj X ⟶ Z' X} {w' : ∀ X, Z' X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
    (hd' : ∀ X, Triangle.mk (α'.app X) (v' X) (w' X) ∈ distTriang D')
    (E : D ⥤ D) (T : D ⥤ D') (E' : D' ⥤ D') {_ : E.CommShift ℤ} {_ : T.CommShift ℤ}
    {_ : E'.CommShift ℤ} (LT : C ⥤ C')
    (q : T ⋙ E' ≅ E ⋙ T)
    (ex : Tri ⋙ T.mapTriangle ⟶ LT ⋙ Tri') {X : C} {Y' : C'} (g : LT.obj X ⟶ Y')
    (a : (E.mapTriangle.obj ((ofTriangleFunctor Tri e₁ e₂ hm hT).triangle X)).obj₃ ⟶
      ((ofTriangleFunctor Tri e₁ e₂ hm hT).triangle X).obj₃)
    (a' : (E'.mapTriangle.obj ((ofTriangleFunctor Tri' e₁' e₂' hm' hT').triangle Y')).obj₃ ⟶
      ((ofTriangleFunctor Tri' e₁' e₂' hm' hT').triangle Y').obj₃)
    (h : E'.map (ex.app X).hom₃ ≫ E'.map (Tri'.map g).hom₃ ≫ a' =
      q.hom.app (Tri.obj X).obj₃ ≫ T.map a ≫ (ex.app X).hom₃ ≫ (Tri'.map g).hom₃) :
    E'.map ((ofTriangleFunctor Tri e₁ e₂ hm hT).transportHom hd
        (ofTriangleFunctor Tri' e₁' e₂' hm' hT') hd' T (ex.app X).hom₃) ≫
      E'.map ((ofTriangleFunctor Tri' e₁' e₂' hm' hT').transportMap hd' g) ≫
        (ofTriangleFunctor Tri' e₁' e₂' hm' hT').transportHom hd'
          (ofTriangleFunctor Tri' e₁' e₂' hm' hT') hd' E' a' =
      q.hom.app (Z X) ≫ T.map ((ofTriangleFunctor Tri e₁ e₂ hm hT).transportHom hd
          (ofTriangleFunctor Tri e₁ e₂ hm hT) hd E a) ≫
        (ofTriangleFunctor Tri e₁ e₂ hm hT).transportHom hd
          (ofTriangleFunctor Tri' e₁' e₂' hm' hT') hd' T (ex.app X).hom₃ ≫
        (ofTriangleFunctor Tri' e₁' e₂' hm' hT').transportMap hd' g :=
  transportHom_intertwining (ofTriangleFunctor Tri e₁ e₂ hm hT) hd
    (ofTriangleFunctor Tri' e₁' e₂' hm' hT') hd' E T E' q a (ex.app X).hom₃ g a' h

end FunctorialCone

end Langlands.CategoryTheory
