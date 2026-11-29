import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Coordinates of cycles and classes from a short-complex comparison -/

noncomputable section

universe u

open CategoryTheory

namespace Langlands.Cohomology.ModuleComplex

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
  {S : ShortComplex (ModuleCat.{u} R)} (e : K.sc' n (n + 1) (n + 2) ≅ S)

/-- The cycles of a cochain complex in a positive degree, identified with
the explicit kernel in an isomorphic short complex. -/
def cochainShortCyclesIso : K.cycles (n + 1) ≅ S.moduleCatLeftHomologyData.K :=
  K.cyclesIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    ShortComplex.cyclesMapIso e ≪≫ S.moduleCatCyclesIso

/-- The corresponding comparison to the explicit kernel quotient. -/
def cochainShortHomologyIso : K.homology (n + 1) ≅ S.moduleCatLeftHomologyData.H :=
  K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso e ≪≫ S.moduleCatHomologyIso

@[reassoc]
lemma cochainShortCyclesIso_hom_i :
    (cochainShortCyclesIso K n e).hom ≫ S.moduleCatLeftHomologyData.i =
      K.iCycles (n + 1) ≫ e.hom.τ₂ := by
  simp only [cochainShortCyclesIso, Iso.trans_hom, Category.assoc,
    ShortComplex.moduleCatCyclesIso_hom_i]
  change (K.cyclesIsoSc' n (n + 1) (n + 2) (by simp) (by simp)).hom ≫
    ShortComplex.cyclesMap e.hom ≫ S.iCycles = _
  rw [ShortComplex.cyclesMap_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]

@[reassoc]
lemma cochainShortCyclesIso_inv_i :
    (cochainShortCyclesIso K n e).inv ≫ K.iCycles (n + 1) =
      S.moduleCatLeftHomologyData.i ≫ e.inv.τ₂ := by
  apply (cancel_epi (cochainShortCyclesIso K n e).hom).mp
  rw [Iso.hom_inv_id_assoc, cochainShortCyclesIso_hom_i_assoc]
  have h : e.hom.τ₂ ≫ e.inv.τ₂ = 𝟙 _ :=
    (ShortComplex.π₂.mapIso e).hom_inv_id
  rw [h]
  exact (Category.comp_id _).symm

/-- The homology comparison takes the class of a cycle to the quotient
class of its explicit coordinates. -/
@[reassoc]
lemma cochainShortHomologyIso_homologyπ :
    K.homologyπ (n + 1) ≫ (cochainShortHomologyIso K n e).hom =
      (cochainShortCyclesIso K n e).hom ≫ S.moduleCatLeftHomologyData.π := by
  simp only [cochainShortHomologyIso, cochainShortCyclesIso, Iso.trans_hom, Category.assoc,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc]
  let a := (K.cyclesIsoSc' n (n + 1) (n + 2) (by simp) (by simp)).hom
  change a ≫ (K.sc' n (n + 1) (n + 2)).homologyπ ≫
    ShortComplex.homologyMap e.hom ≫ S.moduleCatHomologyIso.hom =
    a ≫ ShortComplex.cyclesMap e.hom ≫ S.moduleCatCyclesIso.hom ≫ S.moduleCatLeftHomologyData.π
  rw [ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]

end Langlands.Cohomology.ModuleComplex
