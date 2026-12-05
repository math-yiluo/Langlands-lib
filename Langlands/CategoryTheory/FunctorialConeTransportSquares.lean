import Langlands.CategoryTheory.FunctorialCone

/-!
# Transported maps of isomorphisms and pasting of commutative squares

Two consequences of the functoriality of the transported maps of a functorial cone
(`FunctorialCone.transportMap`): the transported map of an isomorphism is an isomorphism, and
commutative squares of maps from a functor are transported to commutative squares.

Three pasting lemmas for commutative squares in a category, stated with the categories as
implicit arguments so that they can be applied to goals whose category instances are given by
large terms: two squares paste to a square, and a square carried by a functor `F₁` and a natural
transformation `F₀ ⟶ G ⋙ F₁` gives a square from `F₀`, also after two further functors.
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

namespace FunctorialCone

section Transport

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F G : C ⥤ D}
  {α : F ⟶ G} (H : FunctorialCone α) {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X}
  {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧} (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)

/-- The transported map of an isomorphism is an isomorphism. -/
theorem isIso_transportMap_hom {X Y : C} (g : X ≅ Y) : IsIso (H.transportMap hd g.hom) :=
  ⟨⟨H.transportMap hd g.inv, by
    rw [← transportMap_comp, Iso.hom_inv_id, transportMap_id], by
    rw [← transportMap_comp, Iso.inv_hom_id, transportMap_id]⟩⟩

/-- Commutative squares of maps from a functor `P` are transported to commutative squares. -/
theorem transportMap_map_comp_eq {B : Type*} [Category* B] (P : B ⥤ C) {X Y X' Y' : B}
    {a : X ⟶ Y} {b : Y ⟶ Y'} {c : X ⟶ X'} {d : X' ⟶ Y'} (hab : a ≫ b = c ≫ d) :
    H.transportMap hd (P.map a) ≫ H.transportMap hd (P.map b) =
      H.transportMap hd (P.map c) ≫ H.transportMap hd (P.map d) := by
  rw [← transportMap_comp, ← transportMap_comp, ← P.map_comp, ← P.map_comp, hab]

variable {C' : Type*} [Category* C'] {D' : Type*} [Category* D'] [Preadditive D']
  [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {F' G' : C' ⥤ D'} {α' : F' ⟶ G'} (H' : FunctorialCone α') {Z' : C' → D'}
  {v' : ∀ X, G'.obj X ⟶ Z' X} {w' : ∀ X, Z' X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
  (hd' : ∀ X, Triangle.mk (α'.app X) (v' X) (w' X) ∈ distTriang D')

/-- Intertwining relations through two factorizations are transported: for `E : D ⥤ D`,
`T : D ⥤ D'`, `E' : D' ⥤ D'` and isomorphisms `u : Q ≅ E ⋙ T`, `u' : Q ≅ T ⋙ E'`, if maps
`a : E(H X) ⟶ H X`, `c : T(H X) ⟶ H' X'` and `a' : E'(H' X') ⟶ H' X'` satisfy
`u ≫ T(a) ≫ c = u' ≫ E'(c) ≫ a'`, then the transported maps satisfy the same relation. -/
theorem app_comp_map_transportHom_comp_transportHom (E : D ⥤ D) (T : D ⥤ D') (E' : D' ⥤ D')
    {Q : D ⥤ D'} (u : Q ≅ E ⋙ T) (u' : Q ≅ T ⋙ E') {X : C} {X' : C'}
    (a : E.obj (H.functor.obj X) ⟶ H.functor.obj X)
    (c : T.obj (H.functor.obj X) ⟶ H'.functor.obj X')
    (a' : E'.obj (H'.functor.obj X') ⟶ H'.functor.obj X')
    (h : u.hom.app (H.functor.obj X) ≫ T.map a ≫ c =
      u'.hom.app (H.functor.obj X) ≫ E'.map c ≫ a') :
    u.hom.app (Z X) ≫ T.map (H.transportHom hd H hd E a) ≫ H.transportHom hd H' hd' T c =
      u'.hom.app (Z X) ≫ E'.map (H.transportHom hd H' hd' T c) ≫
        H'.transportHom hd' H' hd' E' a' := by
  rw [map_transportHom_comp_transportHom, map_transportHom_comp_transportHom,
    app_comp_transportHom, app_comp_transportHom, h]

end Transport

end FunctorialCone

section Squares

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} {_ : Category.{v₁} C} {D : Type u₂} {_ : Category.{v₂} D}
  {E : Type u₃} {_ : Category.{v₃} E}

/-- Pasting two commutative squares. -/
theorem comp_comp_eq_of_eq {A A' B B' U U' : C} {a : A ⟶ A'} {v' : A' ⟶ B'} {v : A ⟶ B}
    {b : B ⟶ B'} {c : B' ⟶ U'} {d : B ⟶ U} {n : U ⟶ U'} (h₁ : a ≫ v' = v ≫ b)
    (h₂ : b ≫ c = d ≫ n) : a ≫ v' ≫ c = v ≫ d ≫ n := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- An intertwining relation `w ≫ x ≫ v = r ≫ F(v) ≫ a'` followed by a map `m` that intertwines
`a'` with `a`, `F(m) ≫ a = a' ≫ m`, gives the intertwining relation of `v ≫ m`. -/
theorem comp_comp_comp_eq_of_comm (F : C ⥤ C) {P Q R M M' : C} {w : P ⟶ Q} {x : Q ⟶ R}
    {v : R ⟶ M} {r : P ⟶ F.obj R} {a' : F.obj M ⟶ M} {m : M ⟶ M'} {a : F.obj M' ⟶ M'}
    (h : w ≫ x ≫ v = r ≫ F.map v ≫ a') (hm : F.map m ≫ a = a' ≫ m) :
    w ≫ x ≫ v ≫ m = r ≫ F.map (v ≫ m) ≫ a := by
  calc w ≫ x ≫ v ≫ m = (w ≫ x ≫ v) ≫ m := by simp only [Category.assoc]
    _ = (r ≫ F.map v ≫ a') ≫ m := by rw [h]
    _ = r ≫ F.map (v ≫ m) ≫ a := by rw [F.map_comp]; simp only [Category.assoc, hm]

/-- A commutative square `G m ≫ t' ≫ s' = t ≫ s ≫ n` is carried by `F₁` and a natural
transformation `α : F₀ ⟶ G ⋙ F₁` to a commutative square starting with `F₀ m`. -/
theorem map_comp_app_comp_map_eq {F₀ : C ⥤ E} {G : C ⥤ D} {F₁ : D ⥤ E} (α : F₀ ⟶ G ⋙ F₁)
    {V V' : C} (m : V ⟶ V') {W W' U U' : D} {t : G.obj V ⟶ W} {s : W ⟶ U} {t' : G.obj V' ⟶ W'}
    {s' : W' ⟶ U'} {n : U ⟶ U'} (key : G.map m ≫ t' ≫ s' = t ≫ s ≫ n) :
    F₀.map m ≫ (α.app V' ≫ F₁.map t') ≫ F₁.map s' =
      ((α.app V ≫ F₁.map t) ≫ F₁.map s) ≫ F₁.map n := by
  have key' := congrArg F₁.map key
  simp only [Functor.map_comp] at key'
  simp only [Category.assoc]
  rw [α.naturality_assoc, Functor.comp_map, key']

variable {E' : Type u₄} {_ : Category.{v₄} E'} {E'' : Type u₅} {_ : Category.{v₅} E''}

/-- `map_comp_app_comp_map_eq` followed by two functors `Q` and `R`. -/
theorem map_map_comp_app_comp_map_eq (R : E' ⥤ E'') (Q : E ⥤ E') {F₀ : C ⥤ E} {G : C ⥤ D}
    {F₁ : D ⥤ E} (α : F₀ ⟶ G ⋙ F₁) {V V' : C} (m : V ⟶ V') {W W' U U' : D}
    {t : G.obj V ⟶ W} {s : W ⟶ U} {t' : G.obj V' ⟶ W'} {s' : W' ⟶ U'} {n : U ⟶ U'}
    (key : G.map m ≫ t' ≫ s' = t ≫ s ≫ n) :
    R.map (Q.map (F₀.map m)) ≫ R.map (Q.map ((α.app V' ≫ F₁.map t') ≫ F₁.map s')) =
      R.map (Q.map ((α.app V ≫ F₁.map t) ≫ F₁.map s)) ≫ R.map (Q.map (F₁.map n)) := by
  have h := congrArg (fun x => R.map (Q.map x)) (map_comp_app_comp_map_eq α m key)
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  exact h

end Squares

end Langlands.CategoryTheory
