import Langlands.MathlibBase
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Adjunctions on categories of triangles
-/

open CategoryTheory CategoryTheory.Functor Pretriangulated

namespace Langlands.DerivedCone

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

/-- A natural transformation compatible with shifts induces a natural transformation on
categories of triangles, by applying it at all three vertices. -/
def mapTriangleNatTrans {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
    (α : F ⟶ G) [NatTrans.CommShift α ℤ] : F.mapTriangle ⟶ G.mapTriangle where
  app T :=
    { hom₁ := α.app T.obj₁
      hom₂ := α.app T.obj₂
      hom₃ := α.app T.obj₃
      comm₁ := α.naturality T.mor₁
      comm₂ := α.naturality T.mor₂
      comm₃ := by
        simp only [mapTriangle_obj, Triangle.mk_obj₁, Triangle.mk_mor₃,
          Category.assoc, NatTrans.shift_app_comm, α.naturality_assoc] }
  naturality _ _ f := Triangle.hom_ext _ _
    (α.naturality f.hom₁) (α.naturality f.hom₂) (α.naturality f.hom₃)

variable {L : C ⥤ D} {R : D ⥤ C} [L.CommShift ℤ] [R.CommShift ℤ]
  (adj : L ⊣ R) [adj.CommShift ℤ]

/-- An adjunction compatible with shifts induces an adjunction between the functors on
categories of triangles. Its unit and counit are given componentwise. -/
def mapTriangleAdjunction : L.mapTriangle ⊣ R.mapTriangle where
  unit := (mapTriangleIdIso C).inv ≫ mapTriangleNatTrans adj.unit ≫ (mapTriangleCompIso L R).hom
  counit := (mapTriangleCompIso R L).inv ≫ mapTriangleNatTrans adj.counit ≫ (mapTriangleIdIso D).hom
  left_triangle_components T := by
    ext <;> simp [mapTriangleNatTrans, CategoryTheory.Functor.mapTriangle, adj.left_triangle_components]
  right_triangle_components T := by
    ext <;> simp [mapTriangleNatTrans, CategoryTheory.Functor.mapTriangle, adj.right_triangle_components]

@[simp]
theorem mapTriangleAdjunction_unit_hom₁ (T : Triangle C) :
    ((mapTriangleAdjunction adj).unit.app T).hom₁ = adj.unit.app T.obj₁ := by
  simp [mapTriangleAdjunction, mapTriangleNatTrans]

@[simp]
theorem mapTriangleAdjunction_unit_hom₂ (T : Triangle C) :
    ((mapTriangleAdjunction adj).unit.app T).hom₂ = adj.unit.app T.obj₂ := by
  simp [mapTriangleAdjunction, mapTriangleNatTrans]

@[simp]
theorem mapTriangleAdjunction_unit_hom₃ (T : Triangle C) :
    ((mapTriangleAdjunction adj).unit.app T).hom₃ = adj.unit.app T.obj₃ := by
  simp [mapTriangleAdjunction, mapTriangleNatTrans]

@[simp]
theorem mapTriangleAdjunction_counit_hom₁ (T : Triangle D) :
    ((mapTriangleAdjunction adj).counit.app T).hom₁ = adj.counit.app T.obj₁ := by
  simp [mapTriangleAdjunction, mapTriangleNatTrans]

@[simp]
theorem mapTriangleAdjunction_counit_hom₂ (T : Triangle D) :
    ((mapTriangleAdjunction adj).counit.app T).hom₂ = adj.counit.app T.obj₂ := by
  simp [mapTriangleAdjunction, mapTriangleNatTrans]

@[simp]
theorem mapTriangleAdjunction_counit_hom₃ (T : Triangle D) :
    ((mapTriangleAdjunction adj).counit.app T).hom₃ = adj.counit.app T.obj₃ := by
  simp [mapTriangleAdjunction, mapTriangleNatTrans]

end Langlands.DerivedCone
