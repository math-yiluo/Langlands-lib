import Langlands.MathlibBase
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # Objects at which the unit of an adjunction with triangulated left adjoint is invertible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace Langlands.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The objects `X` at which the unit `X ⟶ G (F X)` of the adjunction `adj : F ⊣ G` is an
isomorphism. -/
def unitIsoLocus : ObjectProperty C :=
  fun X ↦ IsIso (adj.unit.app X)

lemma unitIsoLocus_iff (X : C) : unitIsoLocus adj X ↔ IsIso (adj.unit.app X) :=
  Iff.rfl

/-- The objects at which the unit is invertible are closed under isomorphisms. -/
instance : (unitIsoLocus adj).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : IsIso (adj.unit.app X) := hX
    have h : adj.unit.app Y = e.inv ≫ adj.unit.app X ≫ (F ⋙ G).map e.hom := by
      rw [← adj.unit.naturality e.hom, Functor.id_map, Iso.inv_hom_id_assoc]
    change IsIso (adj.unit.app Y)
    rw [h]
    infer_instance

section Shift

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]

/-- The unit is invertible at `X⟦n⟧` whenever it is invertible at `X`. -/
lemma unitIsoLocus_shift {X : C} (hX : unitIsoLocus adj X) (n : ℤ) :
    unitIsoLocus adj (X⟦n⟧) := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : IsIso (adj.unit.app X) := hX
  have h : IsIso (adj.unit.app (X⟦n⟧) ≫ ((F ⋙ G).commShiftIso n).hom.app X) := by
    rw [adj.unit_app_commShiftIso_hom_app ℤ n X]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (((F ⋙ G).commShiftIso n).hom.app X)

end Shift

section Triangulated

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The unit is invertible at every zero object. -/
lemma unitIsoLocus_of_isZero {X : C} (hX : IsZero X) : unitIsoLocus adj X := by
  have : G.Additive := adj.right_adjoint_additive
  exact isIso_of_source_target_iso_zero _ hX.isoZero ((F ⋙ G).map_isZero hX).isoZero

/-- For a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, the unit is invertible at `X₂`
whenever it is invertible at `X₁` and `X₃`. -/
lemma unitIsoLocus_ext₂ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : unitIsoLocus adj T.obj₁) (h₃ : unitIsoLocus adj T.obj₃) :
    unitIsoLocus adj T.obj₂ := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : G.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : IsIso (adj.unit.app T.obj₁) := h₁
  have : IsIso (adj.unit.app T.obj₃) := h₃
  let φ : T ⟶ (F ⋙ G).mapTriangle.obj T :=
    Triangle.homMk _ _ (adj.unit.app T.obj₁) (adj.unit.app T.obj₂) (adj.unit.app T.obj₃)
      (adj.unit.naturality T.mor₁) (adj.unit.naturality T.mor₂) (by
        dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₃]
        rw [← adj.unit_app_commShiftIso_hom_app ℤ (1 : ℤ) T.obj₁, ← Category.assoc,
          ← Category.assoc]
        congr 1
        exact adj.unit.naturality T.mor₃)
  exact isIso₂_of_isIso₁₃ φ hT ((F ⋙ G).map_distinguished T hT)
    (inferInstanceAs (IsIso (adj.unit.app T.obj₁)))
    (inferInstanceAs (IsIso (adj.unit.app T.obj₃)))

/-- For an adjunction whose left adjoint is a triangulated functor, the objects at which the unit
is invertible form a triangulated subcategory. -/
instance : (unitIsoLocus adj).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, unitIsoLocus_of_isZero adj (isZero_zero C)⟩
  isStableUnderShiftBy n := ⟨fun _ hX ↦ unitIsoLocus_shift adj hX n⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (unitIsoLocus_ext₂ adj T hT h₁ h₃)

end Triangulated

end Langlands.Adjunction
