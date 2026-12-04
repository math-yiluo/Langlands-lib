import Langlands.Cohomology.CompactSoft.AcyclicityProof

/-! # Ordinary cohomology of `c`-soft sheaves on compact Hausdorff spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.TopologicalDerivedSections

open Langlands.Sheaf.CompactSoft

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- On a compact space every global section has compact support. -/
theorem compactSupport_submodule_eq_top [CompactSpace X] (F : X.Presheaf (ModuleCat.{u} R)) :
    Langlands.Sheaf.CompactSupport.submodule F = ⊤ :=
  eq_top_iff.mpr fun s _ => (Langlands.Sheaf.CompactSupport.isClosed_support F s).isCompact

instance isIso_compactSupport_inclusion [CompactSpace X] :
    IsIso (Langlands.Sheaf.CompactSupport.inclusion (X := X) (R := R)) := by
  have (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
      IsIso ((Langlands.Sheaf.CompactSupport.inclusion (X := X) (R := R)).app F) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨Subtype.val_injective, fun s => ⟨⟨s, ?_⟩, rfl⟩⟩
    rw [compactSupport_submodule_eq_top]
    trivial
  exact NatIso.isIso_of_isIso_app _

instance isIso_forgetSupport [CompactSpace X] (n : ℕ) :
    IsIso (forgetSupport X R n) := by
  let τ := Langlands.Sheaf.CompactSupport.inclusion (X := X) (R := R)
  refine ⟨⟨NatTrans.rightDerived (inv τ) n, ?_, ?_⟩⟩
  · change NatTrans.rightDerived τ n ≫ NatTrans.rightDerived (inv τ) n = 𝟙 _
    rw [← NatTrans.rightDerived_comp, IsIso.hom_inv_id, NatTrans.rightDerived_id]
  · change NatTrans.rightDerived (inv τ) n ≫ NatTrans.rightDerived τ n = 𝟙 _
    rw [← NatTrans.rightDerived_comp, IsIso.inv_hom_id, NatTrans.rightDerived_id]

/-- On a compact space, compactly supported cohomology is ordinary cohomology. -/
def compactOrdinaryIso [CompactSpace X] (n : ℕ) :
    compactCohomology X R n ≅ ordinaryCohomology X R n :=
  asIso (forgetSupport X R n)

/-- On a compact Hausdorff space a `c`-soft module sheaf has no ordinary cohomology in
positive degrees. -/
theorem isZero_ordinaryCohomology_of_isCSoft [CompactSpace X] [T2Space X]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (hF : IsCSoft F) (q : ℕ) :
    IsZero ((ordinaryCohomology X R (q + 1)).obj F) :=
  (cSoftAcyclicity X R F hF q).of_iso ((compactOrdinaryIso (q + 1)).app F).symm

/-- On a compact Hausdorff space a flasque module sheaf has no ordinary cohomology in
positive degrees. -/
theorem isZero_ordinaryCohomology_of_isFlasque [CompactSpace X] [T2Space X]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) [F.IsFlasque] (q : ℕ) :
    IsZero ((ordinaryCohomology X R (q + 1)).obj F) :=
  isZero_ordinaryCohomology_of_isCSoft F (isCSoft_of_isFlasque F) q

end Langlands.Cohomology.TopologicalDerivedSections
