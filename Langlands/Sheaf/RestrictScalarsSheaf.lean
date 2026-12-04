import Langlands.Sheaf.TopologicalLocalExactness
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Flasque

/-! # Restriction of scalars for sheaves of modules -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option autoImplicit false

universe u

namespace Langlands.Sheaf.RestrictScalarsSheaf

variable {X : TopCat.{u}} {K L : Type u} [CommRing K] [CommRing L] (f : K →+* L)

theorem isSheaf_comp (F : TopCat.Sheaf (ModuleCat.{u} L) X) :
    TopCat.Presheaf.IsSheaf (F.obj ⋙ ModuleCat.restrictScalars.{u} f) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} K))]
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} L)) _).mp F.property

/-- Restriction of scalars along `f`, sectionwise, on sheaves of modules. -/
def functor : TopCat.Sheaf (ModuleCat.{u} L) X ⥤ TopCat.Sheaf (ModuleCat.{u} K) X where
  obj F := ⟨F.obj ⋙ ModuleCat.restrictScalars.{u} f, isSheaf_comp f F⟩
  map φ := ObjectProperty.homMk (Functor.whiskerRight φ.hom _)

instance functor_additive : (functor (X := X) f).Additive where
  map_add := by
    intro _ _ _ _
    apply ObjectProperty.hom_ext
    ext U s
    rfl

/-- Restriction of scalars preserves exactness of short complexes of sheaves: exactness is
checked locally on sections, which do not change. -/
theorem map_exact (S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} L) X)) (hS : S.Exact) :
    (S.map (functor f)).Exact := by
  have h := (TopologicalLocalExactness.exact_iff_locally S).1 hS
  exact (TopologicalLocalExactness.exact_iff_locally _).2 fun V c hc x hx => h V c hc x hx

/-- Restriction of scalars preserves flasqueness. -/
theorem isFlasque (F : TopCat.Sheaf (ModuleCat.{u} L) X) [F.IsFlasque] :
    ((functor f).obj F).IsFlasque where
  epi i := by
    have : Function.Surjective (F.obj.map i) :=
      (ModuleCat.epi_iff_surjective _).1 (TopCat.Presheaf.IsFlasque.epi i)
    exact (ModuleCat.epi_iff_surjective _).2 this

end Langlands.Sheaf.RestrictScalarsSheaf
