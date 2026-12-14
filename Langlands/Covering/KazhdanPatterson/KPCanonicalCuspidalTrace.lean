import Langlands.TraceFormula.AdelicFactorizationLocalControl
import Langlands.Automorphic.GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSpectralProof
import Langlands.TraceFormula.L2Factorization.AdelicSetting
import Langlands.Analysis.TraceClassIdealProof

/-! # Cuspidal compression of the canonical full adelic test action -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula Langlands.Analysis.OperatorIdeals PositiveRealTorus

variable (K : Type) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)

local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K G centralSplitTorusCharacter hPD hG

local instance kpCuspComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K G centralSplitTorusCharacter hPD hG).completeSpace_coe

/-- The full adelic operator compressed to the canonical cuspidal subspace. -/
def kpCanonicalCuspidalCompression (f : AdelicGroupPoints K G → ℂ) (hf : Integrable f Measure.haar) :
    Cusp →L[ℂ] Cusp :=
  (Cusp).orthogonalProjectionOnto ∘L canonicalIntegratedAction K G hG f hf ∘L (Cusp).subtypeL

set_option maxHeartbeats 1600000 in
/-- Transfer trace class of a smooth adelic test through the unitary identification
of the positive-torus and canonical cuspidal spaces. -/
theorem kpCanonicalCuspidalCompression_traceClass (f : AdelicGroupPoints K G → ℂ)
    (hf : Integrable f Measure.haar) (ht : IsAdelicTestFunction K G f) :
    IsTraceClass (kpCanonicalCuspidalCompression K G hPD hG f hf) := by
  let := canonical_finiteIndex K G hG
  let := normOneHaar_isMulRightInvariant_of_connectedReductive K G hG
  let T := canonicalTorus K G
  let i := canonicalComponent K G
  let hq := canonicalSubgroup_eq_imageSubgroup K G
  let hi := canonical_characterRestrict_injective K G centralSplitTorusCharacter hG
  have hs := isSplitComponent_canonicalComponent K G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hc := hs.1.2
  let P := fullAEL2CuspidalSubmodule K G hPD hG T i hi I e hc
  let : CompleteSpace P :=
    (fullAEL2CuspidalClosedSubmodule K G hPD hG T i hi I e hc).isClosed.completeSpace_coe
  let B := fullAEL2CuspidalIntegratedAction K G hPD hG T i hi I e hc Measure.haar f hf
  let test : C_c(AdelicGroupPoints K G, ℂ) := ⟨⟨f, ht.1.1⟩, ht.2.1⟩
  have hB : IsTraceClass B :=
    (groupSchemeFullAEL2CuspidalSpectral K G hPD hG T i hi I e hc).2.1 test hf ht
  let U : P ≃ₗᵢ[ℂ] Cusp := fullAEL2CuspidalEquiv K G hPD hG hq hi I e hc
  let L := U.toLinearIsometry.toContinuousLinearMap
  let R := U.symm.toLinearIsometry.toContinuousLinearMap
  let π := fullAEL2CuspidalBoundedRightAction K G hPD hG T i hi I e hc
  have hInv := canonicalMeasure_rightInvariant K G centralSplitTorusCharacter hG
  have hval (x : Cusp) : canonicalIntegratedAction K G hG f hf x.val =
      (U (B (U.symm x)) : Cusp).val := by
    let j := (Cusp).subtypeₗᵢ.comp U.toLinearIsometry
    change (∫ g, f g • L2Factorization.Rb K G hG g x.val ∂Measure.haar) =
      j (∫ g, f g • π g (U.symm x) ∂Measure.haar)
    rw [← j.integral_comp_comm]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun g => ?_
    have he : U (π g (U.symm x)) =
        canonicalFullAEL2CuspidalBoundedRightAction K G hPD hG g (U (U.symm x)) :=
      fullAEL2CuspidalEquiv_rightAction K G hPD hG hq hi I e hc hInv g (U.symm x)
    rw [U.apply_symm_apply] at he
    dsimp only
    rw [map_smul]
    exact congrArg (fun y : Cusp => f g • y.val) he.symm
  have he : kpCanonicalCuspidalCompression K G hPD hG f hf = L ∘L B ∘L R := by
    ext1 x
    change (Cusp).orthogonalProjectionOnto (canonicalIntegratedAction K G hG f hf x.val) = _
    rw [hval]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  rw [he]
  exact isTraceClass_sandwich B L R hB

/-- Left invariance of the adelic test yields a fixed image in the ambient space. -/
theorem kpCanonicalIntegratedAction_fixed (f : AdelicGroupPoints K G → ℂ)
    (hf : Integrable f Measure.haar) (k : AdelicGroupPoints K G) (hk : ∀ a, f (k * a) = f a)
    (x : Lp ℂ 2 (canonicalMeasure K G)) :
    canonicalL2RightAction K G centralSplitTorusCharacter hG k
      (canonicalIntegratedAction K G hG f hf x) = canonicalIntegratedAction K G hG f hf x := by
  have hm (y : Lp ℂ 2 (canonicalMeasure K G)) : AEStronglyMeasurable
      (fun a => L2Factorization.Rb K G hG a y) Measure.haar := by
    let : SecondCountableTopologyEither (AdelicGroupPoints K G) (Lp ℂ 2 (canonicalMeasure K G)) :=
      secondCountableTopologyEither_of_left _ _
    exact (L2Factorization.continuous_Rb K G hG y).stronglyMeasurable.aestronglyMeasurable
  exact integratedIsometricAction_leftFixed Measure.haar (L2Factorization.Rb K G hG)
    (L2Factorization.norm_Rb K G hG) hm f hf k hk x

end Langlands.KazhdanPatterson
