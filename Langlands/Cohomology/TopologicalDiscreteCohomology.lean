import Langlands.Cohomology.DerivedComparison
import Langlands.Cohomology.TopologicalDerivedSections
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Exact global sections on a discrete space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open Langlands.Sheaf.CompactSupport (globalSections)

namespace Langlands.Cohomology.TopologicalDerivedSections

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (T : TopCat.{u}) [DiscreteTopology T] (R : Type u) [CommRing R]

/-- Global sections on a discrete space preserve epimorphisms. -/
instance globalSections_preservesEpimorphisms_of_discrete :
    (globalSections (X := T) (R := R)).PreservesEpimorphisms where
  preserves {F G} f _ := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    let U : T → Opens T := fun x => ⟨{x}, isOpen_discrete {x}⟩
    let iU : ∀ x : T, U x ⟶ ⊤ := fun _ => homOfLE le_top
    have hcover : (⊤ : Opens T) ≤ iSup U := fun x _ => le_iSup U x (by simp [U])
    have hloc : TopCat.Presheaf.IsLocallySurjective f.hom := by
      apply (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2
      intro x
      let E := TopCat.Sheaf.forget (ModuleCat.{u} R) T ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x
      have : E.PreservesEpimorphisms :=
        NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels E
      exact (ModuleCat.epi_iff_surjective (E.map f)).mp inferInstance
    have lift (x : T) : ∃ t : F.obj.obj (op (U x)),
        f.hom.app (op (U x)) t = G.obj.map (iU x).op s := by
      obtain ⟨V, hVT, ⟨t, ht⟩, hxV⟩ :=
        (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp hloc ⊤ s x (by simp)
      let i : U x ⟶ V := homOfLE (show U x ≤ V from Set.singleton_subset_iff.mpr hxV)
      refine ⟨F.obj.map i.op t, ?_⟩
      rw [NatTrans.naturality_apply, ht]
      exact TopCat.Presheaf.restrict_restrict (F := G.obj) (leOfHom i) hVT s
    choose t ht using lift
    have hcompat : TopCat.Presheaf.IsCompatible F.obj U t := by
      intro x y
      by_cases h : x = y
      · subst y
        rfl
      · have hd : U x ⊓ U y = ⊥ := by
          ext z
          change (z = x ∧ z = y) ↔ z ∈ (∅ : Set T)
          simp only [Set.mem_empty_iff_false, iff_false]
          exact fun ⟨hx, hy⟩ => h (hx.symm.trans hy)
        have hz : IsZero (F.obj.obj (op (U x ⊓ U y))) :=
          (IsZero.iff_id_eq_zero _).mpr ((F.isTerminalOfEqEmpty hd).hom_ext _ _)
        have := ModuleCat.isZero_iff_subsingleton.mp hz
        exact Subsingleton.elim _ _
    obtain ⟨v, hv, _⟩ := F.existsUnique_gluing' U ⊤ iU hcover t hcompat
    refine ⟨v, G.eq_of_locally_eq' U ⊤ iU hcover _ _ (fun x => ?_)⟩
    change G.obj.map (iU x).op (f.hom.app (op ⊤) v) = _
    rw [← NatTrans.naturality_apply, hv x, ht x]

/-- The higher ordinary cohomology of every module sheaf on a discrete space vanishes. -/
theorem isZero_ordinaryCohomology_succ_of_discrete (F : ModuleSheaf T R) (n : ℕ) :
    IsZero ((ordinaryCohomology T R (n + 1)).obj F) := by
  let Γ := globalSections (X := T) (R := R)
  have : Γ.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels Γ
  let I := injectiveResolution F
  exact (Γ.map_isZero (I.cocomplex_exactAt_succ n).isZero_homology).of_iso
    (I.isoRightDerivedObj Γ (n + 1) ≪≫ DerivedComparison.mapHomologyIso Γ I.cocomplex (n + 1))

end Langlands.Cohomology.TopologicalDerivedSections
