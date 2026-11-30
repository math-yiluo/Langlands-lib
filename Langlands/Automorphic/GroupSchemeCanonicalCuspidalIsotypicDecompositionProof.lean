import Langlands.Automorphic.GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement
import Langlands.Representation.Unitary.InvariantSubspaceDiscreteDecompositionProof
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumProof

/-! # The isotypic Hilbert sum on the canonical cuspidal space -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Analysis Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints PositiveRealTorus

set_option maxHeartbeats 1500000 in
/-- Transport compactness to the canonical action and regroup the resulting discrete sum. -/
theorem groupSchemeCanonicalCuspidalIsotypicDecomposition :
    GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement := by
  intro F _ _ G _ _ hPD hG I _ e S π hcompact
  let := canonical_finiteIndex F G hG
  let := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
  let : CompleteSpace S :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG).completeSpace_coe
  let hq := canonicalSubgroup_eq_imageSubgroup F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := (isSplitComponent_canonicalComponent F G).1.2
  let hT := (isSplitComponent_canonicalComponent F G).1.1.1
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let U : fullAEL2CuspidalSubmodule F G hPD hG (canonicalTorus F G)
      (canonicalComponent F G) hi I e hc ≃ₗᵢ[ℂ] S :=
    fullAEL2CuspidalEquiv F G hPD hG hq hi I e hc
  let dg : Measure (AdelicGroupPoints F G) := Measure.haar
  have hnorm (g : AdelicGroupPoints F G) (x : S) : ‖π g x‖ = ‖x‖ :=
    norm_quotientFullAEL2CuspidalBoundedRightAction F G hPD hG hq hi hc hT hInv g x
  have hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y := fun g =>
    (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hnorm g)
  have hcont (x : S) : Continuous (fun g => π g x) :=
    (quotientFullAEL2CuspidalOrbitMap F G hPD hG hq hi hc hT hInv x).continuous
  have hmeas (x : S) : AEStronglyMeasurable (fun g => π g x) dg :=
    quotientFullAEL2CuspidalOrbit_aestronglyMeasurable F G hPD hG hq hi hc hT hInv dg x
  have hcompactCanonical (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f dg) :
      IsCompactOperator (integratedIsometricAction dg π hnorm hmeas f hf) := by
    let B := fullAEL2CuspidalIntegratedAction F G hPD hG (canonicalTorus F G)
      (canonicalComponent F G) hi I e hc dg f hf
    let C : S →L[ℂ] S :=
      quotientFullAEL2CuspidalIntegratedAction F G hPD hG hq hi hc hT hInv dg f hf
    have heq : integratedIsometricAction dg π hnorm hmeas f hf =
        U.toLinearIsometry.toContinuousLinearMap.comp
          (B.comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
      apply ContinuousLinearMap.ext
      intro x
      change (∫ g, f g • π g x ∂dg) = U (B (U.symm x))
      have h : U (B (U.symm x)) = C (U (U.symm x)) :=
        fullAEL2CuspidalEquiv_integratedAction F G hPD hG hq hi I e hc hInv dg f hf (U.symm x)
      calc
        (∫ g, f g • π g x ∂dg) = C x :=
          (quotientFullAEL2CuspidalIntegratedAction_apply F G hPD hG hq hi hc hT hInv dg f hf x).symm
        _ = U (B (U.symm x)) := (h.trans (congrArg C (U.apply_symm_apply x))).symm
    rw [heq]
    exact ((hcompact f hf).comp_clm U.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
      U.toLinearIsometry.toContinuousLinearMap
  obtain ⟨A, hgood, hpair, hspan, hfin⟩ :=
    invariantSubspaceDiscreteDecomposition dg π hinner hcont (⊤ : Submodule ℂ S)
      isClosed_univ (fun _ _ _ => Submodule.mem_top)
      (fun f hf => (hcompactCanonical f hf).comp_clm _)
  have hA (P : Submodule ℂ S) (hP : P ∈ A) : IsIrreducibleInvariantSubspace π P :=
    (hgood P hP).2
  let (P : A) : CompleteSpace P.val := (hA P.val P.property).2.1.completeSpace_coe
  have hOrtho : OrthogonalFamily ℂ (fun P : A => ↥P.val) (fun P => P.val.subtypeₗᵢ) := by
    apply orthogonalFamily_iff_pairwise.mpr
    intro P Q hPQ
    exact hpair P.property Q.property (fun h => hPQ (Subtype.ext h))
  have hTotal : (⨆ P : A, P.val).topologicalClosure = ⊤ := by
    rwa [← sSup_eq_iSup']
  have hSum := IsHilbertSum.mkInternal (fun P : A => P.val) hOrtho hTotal.ge
  exact ⟨A, hA, hSum, unitaryIsotypicHilbertSum (AdelicGroupPoints F G) S π hinner A hA hSum hfin⟩

end Langlands.Global.RestrictionSplitCentre
