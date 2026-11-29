import Langlands.Automorphic.GroupSchemeCanonicalClassicalCuspidalDensityStatement
import Langlands.Automorphic.GroupSchemeClassicalCuspidalHilbertDensity
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof

/-! # Classical cuspidal density on the canonical adelic quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints PositiveRealTorus

/-- The classical cuspidal image is dense in the full cuspidal Hilbert space of `[G]`. -/
theorem groupSchemeCanonicalClassicalCuspidalDensity :
    GroupSchemeCanonicalClassicalCuspidalDensityStatement := by
  classical
  intro F _ _ G _ _ hPD hG Kinf hK N d rho hN hrho hsmooth
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hs : IsSplitComponent i := isSplitComponent_canonicalComponent F G
  obtain ⟨I, _, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let := canonical_finiteIndex F G hG
  let := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  let dq := positiveRationalQuotientHaarMeasure F G T i
  let hR := haarQuotientMeasureRightInvariant F G T i hi I e hc
  let hRcan := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  let U := canonicalL2Equiv F G
  let A := (canonicalCuspidalFormL2Image F G centralSplitTorusCharacter Kinf rho hsmooth hcalc
    hPD hG hrho hK hN).toSubmodule
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let Apos := cuspidalFormQuotientL2Image F G Kinf rho hsmooth hcalc hPD hG hrho hK hN T i dq hR
  let Spos := fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
  let toLp := positiveCuspidalFormL2ToLp F G Kinf rho hsmooth hcalc hPD hG hrho hK hN T i dq hR
  have hA (v : Lp ℂ 2 (canonicalMeasure F G)) : v ∈ A ↔ U.symm v ∈ Apos :=
    mem_quotientCuspidalFormL2Image_iff F G (canonicalSubgroup_eq_imageSubgroup F G) Kinf rho
      hsmooth hcalc hPD hG hrho hK hN hR hRcan v
  have hS (v : Lp ℂ 2 (canonicalMeasure F G)) : v ∈ S ↔ U.symm v ∈ Spos :=
    mem_canonicalFullAEL2CuspidalSubmodule_iff F G centralSplitTorusCharacter hPD hG v
  change A.topologicalClosure = S
  apply le_antisymm
  · refine A.topologicalClosure_minimal ?_
      (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG)
    intro v hv
    obtain ⟨φ, hφ⟩ := (hA v).mp hv
    change toLp φ = U.symm v at hφ
    rw [hS, ← hφ]
    let ψ := positiveCuspidalFormL2ToContinuousParabolic F G Kinf rho hsmooth hcalc hPD hG
      hrho hK hN T i dq hR φ
    exact positiveParabolicCuspidalL2ToLp_mem_fullAE F G hPD hG T i hi I e hc ψ
  · intro v hv
    change v ∈ closure (A : Set (Lp ℂ 2 (canonicalMeasure F G)))
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let vpos : Spos := ⟨U.symm v, (hS v).mp hv⟩
    obtain ⟨w, ψ, hDist, hψ, hAuto, _, _⟩ :=
      groupSchemeClassicalCuspidalHilbertDensity T i hi I e hc hPD hG hsmooth rho Kinf
        adelicEnvelopingCenterConjugation hN hrho hK.1 vpos ε hε
    obtain ⟨f, hf, hfAuto⟩ :=
      (rationalAutomorphicFunctionComparison F G Kinf rho hsmooth hcalc _).mp hAuto
    have hPull : f.val = positiveQuotientContinuousPullback F G T i ψ := by
      apply Subtype.ext
      apply Subtype.ext
      exact hf
    have hCusp : f.val ∈ normalizedParabolicCuspidalSubrepresentation F G hPD hG := by
      rw [hPull]
      exact (groupSchemeFullAEL2ContinuousCuspidality F G hPD hG T i hi I e hc
        ψ w.val hψ).mp w.property
    let cusp : AdelicCuspidalForms F G Kinf rho hsmooth hcalc hPD hG hrho hK hN :=
      ⟨f, (mem_adelicCuspidalSubrepresentation F G Kinf rho hsmooth hcalc hPD hG hrho hK hN f).mpr
        ⟨hfAuto, (mem_normalizedParabolicCuspidalSubrepresentation_iff F G hPD hG _).mp hCusp⟩⟩
    let rep : PositiveCuspidalFormL2Functions F G Kinf rho hsmooth hcalc hPD hG hrho hK hN T i dq hR :=
      ⟨ψ, ⟨⟨cusp, hPull⟩, (Lp.memLp w.val).ae_eq hψ⟩⟩
    have hRep : toLp rep = w.val :=
      Lp.ext ((coeFn_positiveCuspidalFormL2ToLp F G Kinf rho hsmooth hcalc hPD hG hrho hK hN
        T i dq hR rep).trans hψ.symm)
    refine ⟨U w.val, (hA _).mpr ?_, ?_⟩
    · rw [U.symm_apply_apply]
      exact ⟨rep, hRep⟩
    · calc
        dist v (U w.val) = dist (U (U.symm v)) (U w.val) := by rw [U.apply_symm_apply]
        _ = dist (U.symm v) w.val := U.isometry.dist_eq _ _
        _ < ε := by
          rw [dist_eq_norm]
          exact hDist

end Langlands.Global.RestrictionSplitCentre
