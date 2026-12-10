import Langlands.Geometry.EtaleDerivedResolutionLift

/-! # Independence of ordinary cohomology pullback from the derived category -/

noncomputable section

universe u wY wZ wR wY' wZ' wR'

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open _root_.AlgebraicGeometry _root_.CategoryTheory
open EtaleDerivedSections EtaleInverseImage Langlands.Cohomology

/-- Ordinary cohomology pullback is computed by the same lift of injective
resolutions for every choice of derived categories. -/
theorem cohomologyPullback_eq_of_hasDerivedCategory
    {Y Z : Scheme.{u}} (g : Z ⟶ Y) (R : Type u) [CommRing R]
    [dY : HasDerivedCategory.{wY} (ModuleSheaf Y R)]
    [dZ : HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
    [dR : HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    [dY' : HasDerivedCategory.{wY'} (ModuleSheaf Y R)]
    [dZ' : HasDerivedCategory.{wZ'} (ModuleSheaf Z R)]
    [dR' : HasDerivedCategory.{wR'} (ModuleCat.{u} R)] (q : ℕ) :
    @cohomologyPullback.{u, wY, wZ, wR} Y Z g R _ dY dZ dR q =
      @cohomologyPullback.{u, wY', wZ', wR'} Y Z g R _ dY' dZ' dR' q := by
  apply NatTrans.ext
  funext B
  let J := injectiveResolution B
  let I := injectiveResolution ((inverseImage g R).obj B)
  let ε := AcyclicResolution.mapResolutionAugmentation (inverseImage g R) J.ι
  have : QuasiIso ε := by
    dsimp only [ε, AcyclicResolution.mapResolutionAugmentation]
    infer_instance
  let lift := AcyclicResolution.lift ε (𝟙 _) I.ι
  have h : ε ≫ lift = I.ι := AcyclicResolution.comp_lift_id ε I
  apply (cancel_epi (J.isoRightDerivedObj (sections Y R) q).inv).mp
  exact (@cohomologyPullback_resolutionLift.{u, wY, wZ, wR}
    Y Z g R _ B J I lift dY dZ dR h q).trans
      (@cohomologyPullback_resolutionLift.{u, wY', wZ', wR'}
        Y Z g R _ B J I lift dY' dZ' dR' h q).symm

end Langlands.Geometry.EtaleDerivedGlobalPullback
