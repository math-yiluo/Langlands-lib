import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Functorial cones of natural transformations

In a pretriangulated category every morphism `u : X ⟶ Y` has a distinguished triangle
`X ⟶ Y ⟶ Z ⟶ X[1]`, unique up to a non-unique isomorphism, and a morphism of arrows extends to
a morphism of triangles in a non-unique way. A choice of cones is therefore not a functor, and the
induced maps on the third vertices satisfy no relations in general.

A *functorial cone* of a natural transformation `α : F ⟶ G` of functors `C ⥤ D` to a
pretriangulated category is a functor `H : C ⥤ D` with natural transformations `G ⟶ H` and
`H ⟶ F ⋙ [1]` such that every triangle `F X ⟶ G X ⟶ H X ⟶ F X[1]` is distinguished
(`FunctorialCone`). Any other family of distinguished triangles on the morphisms `α.app X` is
isomorphic to it by isomorphisms of triangles that are the identity on the first two vertices
(`FunctorialCone.comparison`). Conjugating by these isomorphisms carries maps between the third
vertices of functorial cones to maps between the third vertices of the families
(`FunctorialCone.transportHom`, `FunctorialCone.transportMap`). The isomorphisms cancel in
composites, so the conjugated maps satisfy the relations that the original maps satisfy: they are
functorial, compatible with the triangles, with composition of functors and with natural
transformations.
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section FunctorialCone

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D}

/-- A *functorial cone* of a natural transformation `α : F ⟶ G` of functors to a pretriangulated
category: a functor `H` with natural transformations `G ⟶ H` and `H ⟶ F ⋙ [1]` such that every
triangle `F X ⟶ G X ⟶ H X ⟶ F X[1]` is distinguished. -/
structure FunctorialCone (α : F ⟶ G) where
  /-- The functor `H` of third vertices. -/
  functor : C ⥤ D
  /-- The second morphisms `G X ⟶ H X`. -/
  mor₂ : G ⟶ functor
  /-- The third morphisms `H X ⟶ F X[1]`. -/
  mor₃ : functor ⟶ F ⋙ shiftFunctor D (1 : ℤ)
  /-- Every triangle `F X ⟶ G X ⟶ H X ⟶ F X[1]` is distinguished. -/
  distinguished : ∀ X, Triangle.mk (α.app X) (mor₂.app X) (mor₃.app X) ∈ distTriang D

namespace FunctorialCone

variable {α : F ⟶ G} (H : FunctorialCone α)

/-- The distinguished triangle `F X ⟶ G X ⟶ H X ⟶ F X[1]` of a functorial cone. -/
def triangle (X : C) : Triangle D :=
  Triangle.mk (α.app X) (H.mor₂.app X) (H.mor₃.app X)

theorem triangle_distinguished (X : C) : H.triangle X ∈ distTriang D :=
  H.distinguished X

/-- The morphism of triangles `(F g, G g, H g)` of a morphism `g : X ⟶ Y`. -/
@[simps]
def triangleMap {X Y : C} (g : X ⟶ Y) : H.triangle X ⟶ H.triangle Y where
  hom₁ := F.map g
  hom₂ := G.map g
  hom₃ := H.functor.map g
  comm₁ := (α.naturality g).symm
  comm₂ := (H.mor₂.naturality g).symm
  comm₃ := (H.mor₃.naturality g).symm

/-- A distinguished triangle on `α.app X` is isomorphic to the triangle of the functorial cone by
an isomorphism of triangles that is the identity on the first two vertices. -/
theorem exists_iso {X : C} {Z : D} (v : G.obj X ⟶ Z) (w : Z ⟶ (F.obj X)⟦(1 : ℤ)⟧)
    (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    ∃ e : Triangle.mk (α.app X) v w ≅ H.triangle X, e.hom.hom₁ = 𝟙 _ ∧ e.hom.hom₂ = 𝟙 _ := by
  obtain ⟨e, h₁, h₂⟩ := exists_iso_of_arrow_iso _ _ hd (H.triangle_distinguished X)
    (Iso.refl (Arrow.mk (α.app X)))
  exact ⟨e, h₁, h₂⟩

section Comparison

variable {X : C} {Z : D} {v : G.obj X ⟶ Z} {w : Z ⟶ (F.obj X)⟦(1 : ℤ)⟧}

/-- A chosen isomorphism from a distinguished triangle on `α.app X` to the triangle of the
functorial cone that is the identity on the first two vertices. -/
noncomputable def comparison (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    Triangle.mk (α.app X) v w ≅ H.triangle X :=
  (H.exists_iso v w hd).choose

theorem comparison_hom_hom₁ (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    (H.comparison hd).hom.hom₁ = 𝟙 _ :=
  (H.exists_iso v w hd).choose_spec.1

theorem comparison_hom_hom₂ (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    (H.comparison hd).hom.hom₂ = 𝟙 _ :=
  (H.exists_iso v w hd).choose_spec.2

theorem comparison_inv_hom₁ (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    (H.comparison hd).inv.hom₁ = 𝟙 _ := by
  have h := (H.comparison hd).hom_inv_id_triangle_hom₁
  rw [comparison_hom_hom₁] at h
  exact (id_comp _).symm.trans h

theorem comparison_inv_hom₂ (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    (H.comparison hd).inv.hom₂ = 𝟙 _ := by
  have h := (H.comparison hd).hom_inv_id_triangle_hom₂
  rw [comparison_hom_hom₂] at h
  exact (id_comp _).symm.trans h

/-- The isomorphism of third vertices `Z ≅ H X` of the comparison isomorphism. -/
noncomputable def thirdIso (hd : Triangle.mk (α.app X) v w ∈ distTriang D) :
    Z ≅ H.functor.obj X where
  hom := (H.comparison hd).hom.hom₃
  inv := (H.comparison hd).inv.hom₃
  hom_inv_id := (H.comparison hd).hom_inv_id_triangle_hom₃
  inv_hom_id := (H.comparison hd).inv_hom_id_triangle_hom₃

end Comparison

section Family

variable {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)

/-- For a family of distinguished triangles `F X ⟶ G X ⟶ Z X ⟶ F X[1]` on the morphisms
`α.app X`, the map `Z X ⟶ Z Y` of a morphism `g : X ⟶ Y`: the map `H g` of the functorial cone,
conjugated by the comparison isomorphisms. -/
noncomputable def transportMap {X Y : C} (g : X ⟶ Y) : Z X ⟶ Z Y :=
  (H.thirdIso (hd X)).hom ≫ H.functor.map g ≫ (H.thirdIso (hd Y)).inv

theorem transportMap_id (X : C) : H.transportMap hd (𝟙 X) = 𝟙 (Z X) := by
  simp [transportMap, _root_.CategoryTheory.Functor.map_id]

theorem transportMap_comp {X Y Y' : C} (g : X ⟶ Y) (g' : Y ⟶ Y') :
    H.transportMap hd (g ≫ g') = H.transportMap hd g ≫ H.transportMap hd g' := by
  simp [transportMap, _root_.CategoryTheory.Functor.map_comp]

/-- The transported map `Z X ⟶ Z Y` of `g` is the third component of a morphism of triangles
over `F g` and `G g`. -/
theorem exists_triangleHom_transportMap {X Y : C} (g : X ⟶ Y) :
    ∃ θ : Triangle.mk (α.app X) (v X) (w X) ⟶ Triangle.mk (α.app Y) (v Y) (w Y),
      θ.hom₁ = F.map g ∧ θ.hom₂ = G.map g ∧ θ.hom₃ = H.transportMap hd g := by
  refine ⟨(H.comparison (hd X)).hom ≫ H.triangleMap g ≫ (H.comparison (hd Y)).inv, ?_, ?_, rfl⟩
  · simp only [comp_hom₁, comparison_hom_hom₁, comparison_inv_hom₁, triangleMap_hom₁]
    exact (id_comp _).trans (comp_id _)
  · simp only [comp_hom₂, comparison_hom_hom₂, comparison_inv_hom₂, triangleMap_hom₂]
    exact (id_comp _).trans (comp_id _)

end Family

section Transport

variable {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)
  {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D'] [Preadditive D']
  [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {F' G' : C' ⥤ D'} {α' : F' ⟶ G'} (H' : FunctorialCone α')
  {Z' : C' → D'} {v' : ∀ X, G'.obj X ⟶ Z' X} {w' : ∀ X, Z' X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
  (hd' : ∀ X, Triangle.mk (α'.app X) (v' X) (w' X) ∈ distTriang D')
  {C'' : Type u₅} [Category.{v₅} C''] {D'' : Type u₆} [Category.{v₆} D''] [Preadditive D'']
  [HasZeroObject D''] [HasShift D'' ℤ] [∀ n : ℤ, (shiftFunctor D'' n).Additive]
  [Pretriangulated D''] {F'' G'' : C'' ⥤ D''} {α'' : F'' ⟶ G''} (H'' : FunctorialCone α'')
  {Z'' : C'' → D''} {v'' : ∀ X, G''.obj X ⟶ Z'' X} {w'' : ∀ X, Z'' X ⟶ (F''.obj X)⟦(1 : ℤ)⟧}
  (hd'' : ∀ X, Triangle.mk (α''.app X) (v'' X) (w'' X) ∈ distTriang D'')

/-- For families of distinguished triangles on the morphisms `α.app X` and `α'.app X'`, a functor
`E : D ⥤ D'` and a map `φ : E(H X) ⟶ H' X'` between third vertices of the functorial cones, the
map `E(Z X) ⟶ Z' X'` obtained by conjugating `φ` with the comparison isomorphisms. -/
noncomputable def transportHom (E : D ⥤ D') {X : C} {X' : C'}
    (φ : E.obj (H.functor.obj X) ⟶ H'.functor.obj X') : E.obj (Z X) ⟶ Z' X' :=
  E.map (H.thirdIso (hd X)).hom ≫ φ ≫ (H'.thirdIso (hd' X')).inv

/-- The maps of a functorial cone are transported by the identity functor to the transported
maps of `FunctorialCone.transportMap`. -/
theorem transportHom_id_functor {X Y : C} (g : X ⟶ Y) :
    H.transportHom hd H hd (𝟭 D) (H.functor.map g) = H.transportMap hd g :=
  rfl

/-- The identity of a third vertex of a functorial cone is transported by the identity functor to
the identity. -/
theorem transportHom_id (X : C) :
    H.transportHom hd H hd (𝟭 D) (𝟙 (H.functor.obj X)) = 𝟙 (Z X) := by
  simp [transportHom]

/-- A morphism of triangles `θ : E(H-triangle of X) ⟶ H'-triangle of X'` is transported to a
morphism of triangles `E(Z-triangle of X) ⟶ Z'-triangle of X'` with the same first two components
and the transported third component. -/
theorem exists_mapTriangle_hom_transportHom (E : D ⥤ D') [E.CommShift ℤ] {X : C} {X' : C'}
    (θ : E.mapTriangle.obj (H.triangle X) ⟶ H'.triangle X') :
    ∃ θ' : E.mapTriangle.obj (Triangle.mk (α.app X) (v X) (w X)) ⟶
        Triangle.mk (α'.app X') (v' X') (w' X'),
      θ'.hom₁ = θ.hom₁ ∧ θ'.hom₂ = θ.hom₂ ∧ θ'.hom₃ = H.transportHom hd H' hd' E θ.hom₃ := by
  refine ⟨E.mapTriangle.map (H.comparison (hd X)).hom ≫ θ ≫ (H'.comparison (hd' X')).inv,
    ?_, ?_, rfl⟩
  · simp only [comp_hom₁, Functor.mapTriangle_map_hom₁, comparison_hom_hom₁, comparison_inv_hom₁]
    erw [E.map_id, id_comp, comp_id]
  · simp only [comp_hom₂, Functor.mapTriangle_map_hom₂, comparison_hom_hom₂, comparison_inv_hom₂]
    erw [E.map_id, id_comp, comp_id]

/-- Precomposition of a transported map with the image of a transported map of the source
family. -/
theorem map_transportMap_comp_transportHom (E : D ⥤ D') {X Y : C} {X' : C'} (g : X ⟶ Y)
    (φ : E.obj (H.functor.obj Y) ⟶ H'.functor.obj X') :
    E.map (H.transportMap hd g) ≫ H.transportHom hd H' hd' E φ =
      H.transportHom hd H' hd' E (E.map (H.functor.map g) ≫ φ) := by
  simp only [transportMap, transportHom, Functor.map_comp, assoc]
  rw [← E.map_comp_assoc (H.thirdIso (hd Y)).inv, Iso.inv_hom_id, E.map_id, id_comp]

/-- Postcomposition of a transported map with a transported map of the target family. -/
theorem transportHom_comp_transportMap (E : D ⥤ D') {X : C} {X' Y' : C'}
    (φ : E.obj (H.functor.obj X) ⟶ H'.functor.obj X') (g : X' ⟶ Y') :
    H.transportHom hd H' hd' E φ ≫ H'.transportMap hd' g =
      H.transportHom hd H' hd' E (φ ≫ H'.functor.map g) := by
  simp [transportMap, transportHom]

/-- Composition of transported maps along two functors `E : D ⥤ D'` and `E' : D' ⥤ D''` is the
transport along `E ⋙ E'` of the composite of the original maps. -/
theorem map_transportHom_comp_transportHom (E : D ⥤ D') (E' : D' ⥤ D'') {X : C} {X' : C'}
    {X'' : C''} (φ : E.obj (H.functor.obj X) ⟶ H'.functor.obj X')
    (ψ : E'.obj (H'.functor.obj X') ⟶ H''.functor.obj X'') :
    E'.map (H.transportHom hd H' hd' E φ) ≫ H'.transportHom hd' H'' hd'' E' ψ =
      H.transportHom hd H'' hd'' (E ⋙ E') (E'.map φ ≫ ψ) := by
  simp only [transportHom, Functor.map_comp, assoc, Functor.comp_map]
  rw [← E'.map_comp_assoc (H'.thirdIso (hd' X')).inv, Iso.inv_hom_id, E'.map_id, id_comp]

/-- A natural transformation `η : E ⟶ E'` followed by a map transported along `E'` is the
transport along `E` of `η` followed by the original map. -/
theorem app_comp_transportHom {E E' : D ⥤ D'} (η : E ⟶ E') {X : C} {X' : C'}
    (φ : E'.obj (H.functor.obj X) ⟶ H'.functor.obj X') :
    η.app (Z X) ≫ H.transportHom hd H' hd' E' φ =
      H.transportHom hd H' hd' E (η.app (H.functor.obj X) ≫ φ) := by
  simp only [transportHom]
  rw [← η.naturality_assoc, assoc]

/-- The transport of an isomorphism is an isomorphism. -/
theorem isIso_transportHom (E : D ⥤ D') {X : C} {X' : C'}
    (φ : E.obj (H.functor.obj X) ⟶ H'.functor.obj X') [IsIso φ] :
    IsIso (H.transportHom hd H' hd' E φ) := by
  unfold transportHom
  infer_instance

/-- Naturality squares are transported: if `E(H g) ≫ ψ = φ ≫ H' g'`, then the transported maps
satisfy `E(transportMap g) ≫ transportHom ψ = transportHom φ ≫ transportMap g'`. -/
theorem transportHom_naturality (E : D ⥤ D') {X Y : C} {X' Y' : C'} (g : X ⟶ Y) (g' : X' ⟶ Y')
    (φ : E.obj (H.functor.obj X) ⟶ H'.functor.obj X')
    (ψ : E.obj (H.functor.obj Y) ⟶ H'.functor.obj Y')
    (h : E.map (H.functor.map g) ≫ ψ = φ ≫ H'.functor.map g') :
    E.map (H.transportMap hd g) ≫ H.transportHom hd H' hd' E ψ =
      H.transportHom hd H' hd' E φ ≫ H'.transportMap hd' g' := by
  rw [map_transportMap_comp_transportHom, transportHom_comp_transportMap, h]

/-- Unit laws are transported: if `φ : E(H X) ⟶ H X` is the component of a natural
transformation `η : E ⟶ 𝟭 D`, then so is its transport `E(Z X) ⟶ Z X`. -/
theorem transportHom_eq_app {E : D ⥤ D} (η : E ⟶ 𝟭 D) {X : C}
    (φ : E.obj (H.functor.obj X) ⟶ H.functor.obj X) (h : φ = η.app (H.functor.obj X)) :
    H.transportHom hd H hd E φ = η.app (Z X) := by
  subst h
  have key := H.app_comp_transportHom hd H hd η (𝟙 (H.functor.obj X))
  rw [transportHom_id] at key
  exact (congrArg (H.transportHom hd H hd E) (comp_id _).symm).trans (key.symm.trans (comp_id _))

/-- Composition laws are transported: if `φ = η ≫ E₂(φ₁) ≫ φ₂` for a natural transformation
`η : E ⟶ E₁ ⋙ E₂`, then the transported maps satisfy the same relation. -/
theorem transportHom_eq_app_comp_map_comp {E : D ⥤ D''} {E₁ : D ⥤ D'} {E₂ : D' ⥤ D''}
    (η : E ⟶ E₁ ⋙ E₂) {X : C} {X' : C'} {X'' : C''}
    (φ : E.obj (H.functor.obj X) ⟶ H''.functor.obj X'')
    (φ₁ : E₁.obj (H.functor.obj X) ⟶ H'.functor.obj X')
    (φ₂ : E₂.obj (H'.functor.obj X') ⟶ H''.functor.obj X'')
    (h : φ = η.app (H.functor.obj X) ≫ E₂.map φ₁ ≫ φ₂) :
    H.transportHom hd H'' hd'' E φ = η.app (Z X) ≫ E₂.map (H.transportHom hd H' hd' E₁ φ₁) ≫
      H'.transportHom hd' H'' hd'' E₂ φ₂ := by
  rw [map_transportHom_comp_transportHom, app_comp_transportHom, h]

/-- Transitivity relations are transported: if `φ ≫ H'' g = η ≫ E₂(φ₁) ≫ φ₂` for a natural
transformation `η : E ⟶ E₁ ⋙ E₂`, then the transported maps satisfy the same relation. -/
theorem transportHom_comp_transportMap_eq_app_comp_map_comp {E : D ⥤ D''} {E₁ : D ⥤ D'}
    {E₂ : D' ⥤ D''} (η : E ⟶ E₁ ⋙ E₂) {X : C} {X' : C'} {X'' Y'' : C''}
    (φ : E.obj (H.functor.obj X) ⟶ H''.functor.obj Y'') (g : Y'' ⟶ X'')
    (φ₁ : E₁.obj (H.functor.obj X) ⟶ H'.functor.obj X')
    (φ₂ : E₂.obj (H'.functor.obj X') ⟶ H''.functor.obj X'')
    (h : φ ≫ H''.functor.map g = η.app (H.functor.obj X) ≫ E₂.map φ₁ ≫ φ₂) :
    H.transportHom hd H'' hd'' E φ ≫ H''.transportMap hd'' g =
      η.app (Z X) ≫ E₂.map (H.transportHom hd H' hd' E₁ φ₁) ≫
        H'.transportHom hd' H'' hd'' E₂ φ₂ := by
  rw [transportHom_comp_transportMap]
  exact H.transportHom_eq_app_comp_map_comp hd H' hd' H'' hd'' η _ φ₁ φ₂ h

/-- Intertwining relations are transported: for `E : D ⥤ D`, `T : D ⥤ D'`, `E' : D' ⥤ D'` and
`η : E ⋙ T ⟶ T ⋙ E'`, if maps `a : E(H X) ⟶ H X`, `c : T(H X) ⟶ H' X'` and
`a' : E'(H' Y') ⟶ H' Y'` satisfy `T(a) ≫ c ≫ H' g = η ≫ E'(c ≫ H' g) ≫ a'`, then the transported
maps satisfy the same relation. -/
theorem map_transportHom_comp_transportHom_comp_transportMap (E : D ⥤ D) (T : D ⥤ D')
    (E' : D' ⥤ D') (η : E ⋙ T ⟶ T ⋙ E') {X : C} {X' Y' : C'}
    (a : E.obj (H.functor.obj X) ⟶ H.functor.obj X) (c : T.obj (H.functor.obj X) ⟶ H'.functor.obj X')
    (g : X' ⟶ Y') (a' : E'.obj (H'.functor.obj Y') ⟶ H'.functor.obj Y')
    (h : T.map a ≫ c ≫ H'.functor.map g =
      η.app (H.functor.obj X) ≫ E'.map (c ≫ H'.functor.map g) ≫ a') :
    T.map (H.transportHom hd H hd E a) ≫ H.transportHom hd H' hd' T c ≫ H'.transportMap hd' g =
      η.app (Z X) ≫ E'.map (H.transportHom hd H' hd' T c ≫ H'.transportMap hd' g) ≫
        H'.transportHom hd' H' hd' E' a' := by
  rw [transportHom_comp_transportMap, map_transportHom_comp_transportHom,
    map_transportHom_comp_transportHom, app_comp_transportHom, h]

end Transport

end FunctorialCone

end FunctorialCone

end Langlands.CategoryTheory
