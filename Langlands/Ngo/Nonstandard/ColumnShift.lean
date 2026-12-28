import Langlands.Ngo.Nonstandard.CapCells

/-! # Removing the shifts from a degree minus one cap coefficient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    {K L : Heart ℓ Y} {u v : ℤ}

/-- Eliminate the two shifts on a cap matrix entry, using full faithfulness
of the common shift and fullness of the heart. -/
def capColumnMap (h : v + (-1) = u)
    (F : K.obj⟦u⟧ ⟶ (L.obj⟦v⟧)⟦(-1 : ℤ)⟧) : K ⟶ L :=
  ObjectProperty.homMk ((shiftFunctor (Db ℓ Y) u).preimage
    (F ≫ (shiftFunctorAdd' (Db ℓ Y) v (-1) u h).inv.app L.obj))

omit [TopologicalSpace.NoetherianSpace Y] in
theorem capColumnMap_shift (h : v + (-1) = u)
    (F : K.obj⟦u⟧ ⟶ (L.obj⟦v⟧)⟦(-1 : ℤ)⟧) :
    (capColumnMap (K := K) (L := L) h F).hom⟦u⟧' =
      F ≫ (shiftFunctorAdd' (Db ℓ Y) v (-1) u h).inv.app L.obj :=
  (shiftFunctor (Db ℓ Y) u).map_preimage _

/-- The natural shift comparison for a prescribed total degree. -/
def capColumnShift (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    (y : Y) (t m l : ℤ) (h : t + m = l) :
    shiftFunctor (Db ℓ Y) t ⋙ stalk ℓ Y y m ≅ stalk ℓ Y y l :=
  let I := (ProEtale.boundedConstructible (coeff ℓ Y)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ Y) 0
  Functor.isoWhiskerRight ((I ⋙ H).shiftIso t m l h) (fiber ℓ Y y)

theorem capColumnShift_minus_one (y : Y) (m : ℤ) (A : Db ℓ Y) :
    (capColumnShift ℓ y (-1) m (m - 1) (by omega)).hom.app A =
      (capStalkShift ℓ y m).hom.app A := by
  let I := (ProEtale.boundedConstructible (coeff ℓ Y)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ Y)
  let a := (H m).map ((I.commShiftIso (-1 : ℤ)).hom.app A)
  let b := ((H 0).shiftIso (-1) m (m - 1) (by omega)).hom.app A.obj
  change (fiber ℓ Y y).map (𝟙 _ ≫ a ≫ 𝟙 _ ≫ b) = (fiber ℓ Y y).map (a ≫ b)
  rw [Category.id_comp, Category.id_comp]

/-- The shift on the target column followed by the cap shift is the
combined shift on the source degree. -/
theorem capColumnShift_comp (y : Y) (h : v + (-1) = u) (m l : ℤ) (hv : v + (m - 1) = l)
    (A : Db ℓ Y) :
    (capStalkShift ℓ y m).hom.app (A⟦v⟧) ≫ (capColumnShift ℓ y v (m - 1) l hv).hom.app A =
      (stalk ℓ Y y m).map ((shiftFunctorAdd' (Db ℓ Y) v (-1) u h).inv.app A) ≫
        (capColumnShift ℓ y u m l (by omega)).hom.app A := by
  rw [← capColumnShift_minus_one]
  let I := (ProEtale.boundedConstructible (coeff ℓ Y)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ Y) 0
  have e := congrArg (fiber ℓ Y y).map
    ((I ⋙ H).shiftIso_hom_app_comp (-1) v u h m (m - 1) l (by omega) hv A)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

/-- Evaluate a degree minus one matrix entry by its map in the heart.
The latter depends on neither the point nor the total degree. -/
theorem capColumnMap_stalk (y : Y) (h : v + (-1) = u)
    (F : K.obj⟦u⟧ ⟶ (L.obj⟦v⟧)⟦(-1 : ℤ)⟧) (m l : ℤ) (hv : v + (m - 1) = l) :
    (stalk ℓ Y y m).map F ≫ (capStalkShift ℓ y m).hom.app (L.obj⟦v⟧) ≫
        (capColumnShift ℓ y v (m - 1) l hv).hom.app L.obj =
      (capColumnShift ℓ y u m l (by omega)).hom.app K.obj ≫
        (heartStalk ℓ y l).map (capColumnMap (K := K) (L := L) h F) := by
  rw [capColumnShift_comp y h m l hv, ← Functor.map_comp_assoc, ← capColumnMap_shift]
  exact (capColumnShift ℓ y u m l (by omega)).hom.naturality
    (capColumnMap (K := K) (L := L) h F).hom

/-- Form the coefficient of a shifted action between the given summands,
then remove the common shift. -/
def capMatrixEntry {D : Db ℓ Y} (h : v + (-1) = u)
    (a : K.obj⟦u⟧ ⟶ D) (b : D ⟶ L.obj⟦v⟧) (T : D ⟶ D⟦(-1 : ℤ)⟧) : K ⟶ L :=
  capColumnMap h (a ≫ T ≫ b⟦(-1 : ℤ)⟧')

theorem capMatrixEntry_stalk {D : Db ℓ Y} (y : Y) (h : v + (-1) = u)
    (a : K.obj⟦u⟧ ⟶ D) (b : D ⟶ L.obj⟦v⟧) (T : D ⟶ D⟦(-1 : ℤ)⟧)
    (m l : ℤ) (hv : v + (m - 1) = l) :
    (stalk ℓ Y y m).map a ≫ (stalk ℓ Y y m).map T ≫ (capStalkShift ℓ y m).hom.app D ≫
        (stalk ℓ Y y (m - 1)).map b ≫ (capColumnShift ℓ y v (m - 1) l hv).hom.app L.obj =
      (capColumnShift ℓ y u m l (by omega)).hom.app K.obj ≫
        (heartStalk ℓ y l).map (capMatrixEntry (K := K) (L := L) h a b T) := by
  have eq := capColumnMap_stalk (K := K) (L := L) y h (a ≫ T ≫ b⟦(-1 : ℤ)⟧') m l hv
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc] at eq
  have nat : (stalk ℓ Y y m).map (b⟦(-1 : ℤ)⟧') ≫
        (capStalkShift ℓ y m).hom.app (L.obj⟦v⟧) =
      (capStalkShift ℓ y m).hom.app D ≫ (stalk ℓ Y y (m - 1)).map b :=
    (capStalkShift ℓ y m).hom.naturality b
  rw [reassoc_of% nat] at eq
  exact eq

end Langlands.Ngo.Nonstandard
