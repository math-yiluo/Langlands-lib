import Langlands.Geometry.EtaleGodement
import Langlands.Geometry.EtaleDerivedSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exactness of étale module sheaves at geometric stalks

The stalks at the geometric points `EtaleGodement.geometricPoint X x`, one over each point `x` of
`X`, are jointly faithful on étale sheaves of modules (`EtaleGodement.fibers_jointlyFaithful`).
Since taking a stalk is exact, an étale sheaf of modules is zero, a short complex of them is exact,
and a morphism of them is an epimorphism as soon as this holds on all these stalks.
-/

noncomputable section

namespace Langlands.Geometry.EtaleStalkExact

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.Geometry.EtaleDerivedSections

universe u

set_option autoImplicit false

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

variable (R) in
/-- The stalk of étale module sheaves at the geometric point over `x`. -/
abbrev stalk (x : X) : ModuleSheaf X R ⥤ ModuleCat.{u} R :=
  (EtaleGodement.geometricPoint X x).sheafFiber

theorem isZero_of_geometricPoint_stalks (F : ModuleSheaf X R)
    (h : ∀ x : X, IsZero ((stalk R x).obj F)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply (EtaleGodement.fibers_jointlyFaithful X R).map_injective
  intro x
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (h x).eq_of_src _ _

theorem exact_of_geometricPoint_stalks (S : ShortComplex (ModuleSheaf X R))
    (h : ∀ x : X, (S.map (stalk R x)).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  apply isZero_of_geometricPoint_stalks
  intro x
  exact ((S.map (stalk R x)).exact_iff_isZero_homology.mp (h x)).of_iso
    (S.mapHomologyIso (stalk R x)).symm

theorem epi_of_geometricPoint_stalks {F G : ModuleSheaf X R} (f : F ⟶ G)
    (h : ∀ x : X, Function.Surjective ((stalk R x).map f).hom) : Epi f := by
  apply Preadditive.epi_of_isZero_cokernel
  apply isZero_of_geometricPoint_stalks
  intro x
  have : Epi ((stalk R x).map f) := (ModuleCat.epi_iff_surjective _).mpr (h x)
  exact (isZero_cokernel_of_epi ((stalk R x).map f)).of_iso (PreservesCokernel.iso (stalk R x) f)

end Langlands.Geometry.EtaleStalkExact
