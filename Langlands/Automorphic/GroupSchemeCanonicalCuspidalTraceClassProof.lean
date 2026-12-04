import Langlands.Automorphic.GroupSchemeCanonicalCuspidalTraceClassStatement
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSpectralProof
import Langlands.Automorphic.GroupSchemePositiveQuotientCuspidalOperatorComparisonProof
import Langlands.Automorphic.GroupSchemePositiveQuotientTestLiftProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Trace class on the canonical cuspidal Hilbert space -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints PositiveRealTorus

/-- Lift a quotient test, use trace class on the positive-torus model, and transport the
norm-one integrated action to the canonical cuspidal Hilbert space. -/
theorem groupSchemeCanonicalCuspidalTraceClass :
    GroupSchemeCanonicalCuspidalTraceClassStatement := by
  intro F _ _ G _ _ hPD hG I _ e f hTest
  let := canonical_finiteIndex F G hG
  let := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let hq := canonicalSubgroup_eq_imageSubgroup F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hs := isSplitComponent_canonicalComponent F G
  let hc := hs.1.2
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let P := fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
  let : CompleteSpace S :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG).completeSpace_coe
  let : CompleteSpace P :=
    (fullAEL2CuspidalClosedSubmodule F G hPD hG T i hi I e hc).isClosed.completeSpace_coe
  let dn : Measure (normOneSubgroup F G) := Measure.haar
  let hf : Integrable f dn := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  obtain ⟨g, hg, hAverage⟩ :=
    groupSchemePositiveQuotientTestLift F G hG T i hi I e hc f hTest
  let hgInt : Integrable g (Measure.haar : Measure (AdelicGroupPoints F G)) :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hTrace := (groupSchemeFullAEL2CuspidalSpectral F G hPD hG T i hi I e hc).2.1 g hgInt hg
  obtain ⟨_, hCompare⟩ :=
    groupSchemePositiveQuotientCuspidalOperatorComparison F G hPD hG T i hi I e hc g hgInt
  let B := normOneFullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc f hf
  let πP := fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
  have hLift :
      fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc Measure.haar g hgInt = B := by
    refine hCompare.trans (ContinuousLinearMap.ext fun x => ?_)
    change (∫ n, (∫ a, g (positivePointMap F G T i a * n)
      ∂normalizedPositiveHaarMeasure F G T i hi I e hc) • πP n x ∂dn) =
      ∫ n, f n • πP n x ∂dn
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun n =>
      congrArg (fun c : ℂ => c • πP n x) (hAverage n)
  have hB : IsTraceClass B := by
    rw [← hLift]
    exact hTrace
  let U : P ≃ₗᵢ[ℂ] S := fullAEL2CuspidalEquiv F G hPD hG hq hi I e hc
  let C := canonicalNormOneCuspidalIntegratedAction F G hPD hG f hf
  let πS := canonicalFullAEL2CuspidalBoundedRightAction F G hPD hG
  let U₁ := U.toLinearIsometry.toContinuousLinearMap
  let U₂ := U.symm.toLinearIsometry.toContinuousLinearMap
  have hC : (U₁.comp B).comp U₂ = C := by
    apply ContinuousLinearMap.ext
    intro x
    change U (∫ n, f n • πP n (U.symm x) ∂dn) = ∫ n, f n • πS n x ∂dn
    calc
      _ = ∫ n, U (f n • πP n (U.symm x)) ∂dn :=
        (U.toLinearIsometry.integral_comp_comm _).symm
      _ = _ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun n => ?_
        change U (f n • πP n (U.symm x)) = f n • πS n x
        have hAct : U (πP n (U.symm x)) = πS n (U (U.symm x)) :=
          fullAEL2CuspidalEquiv_rightAction F G hPD hG hq hi I e hc hInv n (U.symm x)
        rw [map_smul, hAct, U.apply_symm_apply]
  change IsTraceClass C
  rw [← hC]
  exact isTraceClass_sandwich B U₁ U₂ hB

end Langlands.Global.RestrictionSplitCentre
