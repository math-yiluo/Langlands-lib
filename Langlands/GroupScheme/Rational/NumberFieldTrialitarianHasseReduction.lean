import Langlands.GroupScheme.Rational.NumberFieldHasseKernelTypeReduction
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianQuadraticKernel
import Langlands.GroupScheme.Rational.NumberFieldCocycleCoverDescent
import Langlands.Algebra.NumberFieldReducedNormLocalityProof
import Langlands.GroupScheme.Rational.TrialitarianQuadraticQuasiSplitProof

/-! # Reduction of the trialitarian Hasse kernel to a quadratic cover and rank one -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Quasi-split vanishing over totally imaginary fields implies the trialitarian
Hasse kernel theorem. -/
theorem numberFieldTrialitarianTypeDHasse_of_quadratic_reduction
    (hvan : TotallyComplexQuasiSplitTrialitarianCocycleVanishingStatement.{u}) :
    NumberFieldTrialitarianTypeDHasseStatement.{u} := by
  intro F _ _ G _ _ d e hsc habs hD hno L _ _ _ _ ξ hξ
  obtain ⟨Q, hfd, hg, hdeg, htc, _, hqs⟩ :=
    numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing hvan F G d e hsc habs hD hno
  let : FiniteDimensional F Q := hfd
  let : IsGalois F Q := hg
  let : NumberField Q := NumberField.of_module_finite F Q
  let : NumberField.IsTotallyComplex Q := htc
  let b := algebraBaseMap F Q
  let GQ := (GroupScheme.baseChange b).obj G
  let : IsAffineHom GQ.X.hom := hqs.isConnectedReductive.isAffineHom
  let : Smooth GQ.X.hom := hqs.isConnectedReductive.smooth
  obtain ⟨dQ, eQ, hDQ, hnoQ⟩ := d.exists_D4_index_of_not_three_dvd_finrank Q e hD hno
    (by simp [hdeg])
  have hsplit : (ξ.baseChangePullback b).IsTrivial := by
    apply ξ.isTrivial_baseChangePullback_of_numberFieldKernel hξ
    intro M _ _ _ _ ζ _
    exact hvan Q GQ dQ eQ (isSimplyConnectedFieldExtension F Q G hsc)
      (habs.baseChange_of_algebraicExtension (K := Q)) hqs hDQ hnoQ M ζ
  exact ξ.isTrivial_of_trialitarian_quadratic_quasiSplit d e hsc habs hD hno
    Langlands.CentralSimple.numberFieldReducedNormLocality Q hdeg hqs hξ hsplit

end Langlands.GroupScheme
