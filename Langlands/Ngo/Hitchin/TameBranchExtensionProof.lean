import Langlands.Ngo.Hitchin.TameBranchUnits
import Langlands.Ngo.Hitchin.TameSheetExtension
import Langlands.Ngo.Hitchin.TameBranchExtension

/-! # Integral extension from a tame branch -/

noncomputable section
universe u v w t e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

/-- Extend a tame neutral loop by the norm of units on a clopen branch. -/
theorem tameBranchExtension : TameBranchExtensionStatement.{u,v,w,t,e} := by
  intro k _ _ X Z p H D v₀ d J K V E G _ _ τ O _ ht I _ U L M N _ _ _ b R ρ C B y hy
    h s hn hs hh hp F _ _ _ _ _ c ζ σ hσ A _ m hm ho hc hy' T r hT l f β hl hf hβ hβl hβr z hz
  let m' : d.branchTest A ⟶ Over.mk p.left := Over.homMk m hm
  have : IsOpenImmersion (d.branchInclusion m') := ho
  have : IsClosedImmersion (d.branchInclusion m') := hc
  have : Epi f.left := by
    rw [hf]
    have : Surjective (Spec.algebraMap (LaurentSeries k) F) :=
      ⟨fun _ => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
    have : Flat (Spec.algebraMap (LaurentSeries k) F) :=
      Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField (LaurentSeries k)) _)
    exact Flat.epi_of_flat_of_surjective _
  have : Epi f := Over.epi_of_epi_left f
  have hr : Function.Injective r := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of F)).hom).1
  refine d.extend_of_sheet_units E τ U b R ρ C B l f r hr ht hT β h s hn hs hσ
    hβ hβl hp hβr ?_ z hz
  intro a
  have hel : l = d.branchRestriction (F := F) A ≫ m' := Over.OverMorphism.ext hl
  have hef : f = d.genericPoint (F := F) := Over.OverMorphism.ext hf
  rw [hel, hef]
  obtain ⟨u, hu, hu'⟩ := d.branch_units (F := F) τ m' E hy hy' h hh a
  exact ⟨u, Units.ext hu, hu'⟩

end Langlands.Ngo.Hitchin
