import Langlands.AlgebraicGeometry.SpecifiedFreeLatticeTransition
import WeilConjectures.AlgebraicGeometry.ProEtaleLisseOrigin
import WeilConjectures.AlgebraicGeometry.ProEtaleFiniteModelStalks
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleOrigin.Constructible.Regular
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldModuleSheafComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportSection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ConstructibleNakayama

/-!
# Étale realization of the residue of an integral lattice

An integral free basis on a pro-étale cover gives a finite constant model on the
same cover after reduction. The resulting sheaf is the pro-étale comparison pullback
of a finite locally constant étale sheaf. The residue transition entries are the
pointwise reductions of the integral entries.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)
  {X W : Scheme.{u}} (p : W ⟶ X) {n : ℕ}
  {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)}
  (b : Mod.finiteFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) W) n ≅
    (CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.1) p).obj M)

/-- The pro-étale residue sheaf of an integral module object. -/
abbrev latticeResidueSheaf (X : Scheme.{u}) :=
  Mod.extendScalars (padicIntegersToResidueField X ℓ E.1) ⋙ residueFieldModuleSheaf X ℓ E.1

set_option maxHeartbeats 1300000 in
/-- Reducing the basis identifies the pullback of the residue sheaf with the
constant sheaf of coordinate vectors over the residue field. -/
def upperStarLatticeResidueIsoConstant :
    (ProEtale.upperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) p).obj
        ((latticeResidueSheaf ℓ E X).obj M) ≅
      (constantSheaf (Scheme.ProEt.topology W)
        (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1))).obj
          (ModuleCat.of (ResidueFieldCoeff.{u} ℓ E.1) (Fin n → ResidueFieldCoeff.{u} ℓ E.1)) := by
  let q := Profinite.padicIntegersRingObjToResidueField.{u} ℓ E.1
  let N := (Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)).obj M
  let b₀ := extendScalarsCoverBasis q p b
  exact ((residueFieldModuleSheafUpperStarIso ℓ E.1 p).app N).symm ≪≫
    (residueFieldModuleSheaf W ℓ E.1).mapIso b₀.symm ≪≫
    (residueFieldModuleSheafIsoOfSection W ℓ E.1 (residueFieldSectionFac W ℓ E.1)).app _ ≪≫
    finiteCoefficientModEquivalenceFiniteFreeIso (integersResidueField ℓ E.1) W n

local instance : Finite (ResidueFieldCoeff.{u} ℓ E.1) :=
  inferInstanceAs (Finite (ULift.{u + 1} (integersResidueField ℓ E.1)))

include b in
set_option maxHeartbeats 1700000 in
/-- The residue of a lattice with a free basis on a single pro-étale cover is
realized by a finite locally constant étale sheaf. -/
theorem exists_etale_latticeResidue [WeaklyEtale p] [Surjective p] [QuasiCompact p] :
    ∃ B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)),
      Scheme.IsFiniteLocallyConstantSheaf B ∧
      Nonempty ((comparisonUpperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) X).obj B ≅
        (latticeResidueSheaf ℓ E X).obj M) := by
  let κ := ResidueFieldCoeff.{u} ℓ E.1
  let N := (latticeResidueSheaf ℓ E X).obj M
  have h : ∃ (I : Type (u + 1)) (V : I → Scheme.{u}) (g : ∀ i, V i ⟶ X),
      Presieve.ofArrows V g ∈ Scheme.proetalePrecoverage X ∧
      ∀ i, ∃ A : ModuleCat.{u + 1} κ, Finite A ∧
        Nonempty ((ProEtale.upperStar (ModuleCat.{u + 1} κ) (g i)).obj N ≅
          (constantSheaf (Scheme.ProEt.topology (V i)) (ModuleCat.{u + 1} κ)).obj A) := by
    refine ⟨PUnit, fun _ ↦ W, fun _ ↦ p, ?_, fun _ ↦
      ⟨ModuleCat.of κ (Fin n → κ), inferInstance, ⟨upperStarLatticeResidueIsoConstant ℓ E p b⟩⟩⟩
    rw [Presieve.ofArrows_pUnit]
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) inferInstance
  apply (Scheme.proEtale_lisse_origin X κ).2 N
  refine ⟨?_, fun Ω _ _ x ↦ finite_geometricStalk_of_finite_models κ N h Ω x⟩
  obtain ⟨I, V, g, hg, hV⟩ := finiteModels_over κ N h
  exact ⟨I, V, g, hg, fun i ↦ by
    obtain ⟨A, _, hA⟩ := hV i
    exact ⟨A, hA⟩⟩

set_option maxHeartbeats 1900000 in
/-- The transition of the reduced basis has the pointwise reductions of the
transition coefficients of the integral basis. -/
theorem residue_latticeTransition_entry (i j : Fin n)
    (s : C((pullback p p : Scheme.{u}), integers ℓ E.1))
    (hs : Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b) j i =
      Mod.regularEndRingHom (continuousMapCoefficientSectionRingHom _ (integers ℓ E.1) s)) :
    Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p)
        (extendScalarsCoverBasis (Profinite.padicIntegersRingObjToResidueField ℓ E.1) p b)
        (extendScalarsCoverBasis (Profinite.padicIntegersRingObjToResidueField ℓ E.1) p b)) j i =
      Mod.regularEndRingHom (continuousMapCoefficientSectionRingHom _ (integersResidueField ℓ E.1)
        ((⟨integersResidue ℓ E.1, continuous_integersResidue ℓ E.1⟩ :
          C(integers ℓ E.1, integersResidueField ℓ E.1)).comp s)) := by
  let q := Profinite.padicIntegersRingObjToResidueField.{u} ℓ E.1
  let B := extendScalarsCoverBasis q p b
  let unitM := (Mod.extendRestrictAdjunction (coefficientMap q X)).unit.app M
  have hu := extendScalarsCoverBasis_unit q p b
  have h := extendScalars_map_finiteFreeTransitionOnOverlap q (IsPullback.of_hasPullback p p)
    B B b b unitM hu hu
  exact (finFreeEntry_extendScalars q h hs).trans
    (congrArg Mod.regularEndRingHom (Γ_map_padicIntegersToResidueField ℓ E.1 (pullback p p) s))

end Langlands.Henniart.Laumon
