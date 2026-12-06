import Langlands.CategoryTheory.TriangleAdjunction
import Langlands.CategoryTheory.DerivedUnitConeExchange

/-!
# Right mates of exchanges of triangles

A square of triangle functors can be transposed along adjunctions on the source
categories and the categories of triangles. Projecting the result to any vertex is
the mate of the projected square.
-/

open CategoryTheory CategoryTheory.Functor Pretriangulated

namespace Langlands.DerivedCone

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {Ls : D₂ ⥤ D₁} {Rs : D₁ ⥤ D₂}
  [Ls.CommShift ℤ] [Rs.CommShift ℤ]
  (a : L ⊣ R) (b : Ls ⊣ Rs) [b.CommShift ℤ]
  {T₁ : C₁ ⥤ Triangle D₁} {T₂ : C₂ ⥤ Triangle D₂}
  (e : T₂ ⋙ Ls.mapTriangle ⟶ L ⋙ T₁)

/-- The square of first vertices of a square of triangle functors. -/
def triangleSquareπ₁ : TwoSquare (T₂ ⋙ Triangle.π₁) L Ls (T₁ ⋙ Triangle.π₁) :=
  whiskerRight e Triangle.π₁

/-- The square of second vertices of a square of triangle functors. -/
def triangleSquareπ₂ : TwoSquare (T₂ ⋙ Triangle.π₂) L Ls (T₁ ⋙ Triangle.π₂) :=
  whiskerRight e Triangle.π₂

/-- The square of third vertices of a square of triangle functors. -/
def triangleSquareπ₃ : TwoSquare (T₂ ⋙ Triangle.π₃) L Ls (T₁ ⋙ Triangle.π₃) :=
  whiskerRight e Triangle.π₃

@[simp]
theorem triangleSquareπ₁_app (X : C₂) : (triangleSquareπ₁ e).app X = (e.app X).hom₁ := rfl

@[simp]
theorem triangleSquareπ₂_app (X : C₂) : (triangleSquareπ₂ e).app X = (e.app X).hom₂ := rfl

@[simp]
theorem triangleSquareπ₃_app (X : C₂) : (triangleSquareπ₃ e).app X = (e.app X).hom₃ := rfl

/-- The right mate of a square of triangle functors. -/
def triangleExchangeRight : R ⋙ T₂ ⟶ T₁ ⋙ Rs.mapTriangle :=
  mateEquiv a (mapTriangleAdjunction b) e

/-- The first vertex of the right mate of a square of triangle functors. -/
theorem triangleExchangeRight_hom₁ (K : C₁) :
    ((triangleExchangeRight a b e).app K).hom₁ =
      (mateEquiv a b (triangleSquareπ₁ e)).app K := by
  rw [triangleExchangeRight, mateEquiv_app_eq, mateEquiv_app_eq]
  simp only [comp_hom₁, mapTriangleAdjunction_unit_hom₁, mapTriangle_map_hom₁,
    triangleSquareπ₁_app, Triangle.π₁_map, Functor.comp_map, Functor.comp_obj]
  rfl

/-- The second vertex of the right mate of a square of triangle functors. -/
theorem triangleExchangeRight_hom₂ (K : C₁) :
    ((triangleExchangeRight a b e).app K).hom₂ =
      (mateEquiv a b (triangleSquareπ₂ e)).app K := by
  rw [triangleExchangeRight, mateEquiv_app_eq, mateEquiv_app_eq]
  simp only [comp_hom₂, mapTriangleAdjunction_unit_hom₂, mapTriangle_map_hom₂,
    triangleSquareπ₂_app, Triangle.π₂_map, Functor.comp_map, Functor.comp_obj]
  rfl

/-- The third vertex of the right mate of a square of triangle functors. -/
theorem triangleExchangeRight_hom₃ (K : C₁) :
    ((triangleExchangeRight a b e).app K).hom₃ =
      (mateEquiv a b (triangleSquareπ₃ e)).app K := by
  rw [triangleExchangeRight, mateEquiv_app_eq, mateEquiv_app_eq]
  simp only [comp_hom₃, mapTriangleAdjunction_unit_hom₃, mapTriangle_map_hom₃,
    triangleSquareπ₃_app, Triangle.π₃_map, Functor.comp_map, Functor.comp_obj]
  rfl

end Langlands.DerivedCone

namespace Langlands.DerivedCone

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {Ls : D₂ ⥤ D₁} {Rs : D₁ ⥤ D₂}
  (a : L ⊣ R) (b : Ls ⊣ Rs)
  {G₁ F₁ : C₁ ⥤ D₁} {G₂ F₂ : C₂ ⥤ D₂} (e₁ : G₁ ≅ F₁) (e₂ : G₂ ≅ F₂)
  (α : G₂ ⋙ Ls ⟶ L ⋙ G₁) (α' : F₂ ⋙ Ls ⟶ L ⋙ F₁)

/-- Identifying the outside functors of a square identifies its right mate by the
same conjugation. -/
theorem mateEquiv_app_conj
    (h : ∀ X, Ls.map (e₂.inv.app X) ≫ α.app X ≫ e₁.hom.app (L.obj X) = α'.app X)
    (K : C₁) :
    e₂.inv.app (R.obj K) ≫ (mateEquiv a b α).app K ≫ Rs.map (e₁.hom.app K) =
      (mateEquiv a b α').app K := by
  have hunit := b.unit.naturality (e₂.inv.app (R.obj K))
  have hcounit := e₁.hom.naturality (a.counit.app K)
  simp only [Functor.comp_map, Functor.id_map] at hunit
  simp only [Functor.comp_obj, Functor.id_obj] at hcounit
  rw [mateEquiv_app_eq, mateEquiv_app_eq]
  simp only [Category.assoc]
  rw [← Rs.map_comp, hcounit, Rs.map_comp, reassoc_of% hunit,
    ← Rs.map_comp_assoc, ← Rs.map_comp_assoc]
  simp only [Category.assoc, h]

end Langlands.DerivedCone
