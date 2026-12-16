import Langlands.Ngo.Endoscopy.Normalizer
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

/-! # The centre of the complex dual group -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData

variable (D : BasedDatum.{0,0,0})

/-- Evaluating a root of the complex dual tests the corresponding coroot. -/
theorem dualTorusSections_root_eq_one (κ : DualTorus D) (i : D.I) :
    characterLattice.pointCharacters (Tk (X := D.Y) ℂ) _ (dualTorusSections D κ)
      (.ofAdd ((splitPinning (dualDatum D) ℂ).rootDatum.root i)) = 1 ↔
    κ (.ofAdd (D.datum.coroot i)) = 1 := by
  have hi : (splitPinning (dualDatum D) ℂ).rootDatum.root i = charOf ℂ (D.datum.coroot i) :=
    (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinning_root i
  rw [hi, characterLattice.pointCharacters_apply, gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact (Units.mapEquiv
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.toMulEquiv).map_eq_one_iff

/-- The image of the coroot annihilator is the group of sections of the
scheme-theoretic centre, with centrality tested after every pullback. -/
theorem dualCentre_map :
    (dualCentre D).map (dualSection D) =
      (center (complexDual D)).carrier (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) := by
  let p := splitPinning (dualDatum D) ℂ
  ext g
  rw [splitRootKernelCenter ℂ (complexDual D) (Tk (X := D.Y) ℂ) (dualTorusInclusion D)
    p.isConnectedReductive p.isSplitTorus p.isMaximalTorus]
  have hr : Set.range p.rootDatum.root = roots (dualTorusInclusion D) := p.isRootDatum.2.1
  rw [← hr]
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    refine ⟨dualTorusSections D κ, rfl, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (dualTorusSections_root_eq_one D κ i).mpr ((mem_dualCentre D κ).mp hκ i)
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨κ, rfl⟩ := (dualTorusSections D).surjective t
    refine ⟨κ, (mem_dualCentre D κ).mpr ?_, rfl⟩
    intro i
    exact (dualTorusSections_root_eq_one D κ i).mp (ht _ ⟨i, rfl⟩)

/-- The lattice model of the dual centre in the pinned complex realization. -/
def dualCentreSections : dualCentre D ≃*
    (center (complexDual D)).carrier (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) :=
  ((dualCentre D).equivMapOfInjective (dualSection D) (dualSection_injective D)).trans
    (MulEquiv.subgroupCongr (dualCentre_map D))

@[simp] theorem dualCentreSections_val (κ : dualCentre D) :
    (dualCentreSections D κ).val = dualSection D κ.val := rfl

end Langlands.Ngo
