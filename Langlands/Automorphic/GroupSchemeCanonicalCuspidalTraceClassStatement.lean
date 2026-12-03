import Langlands.Automorphic.GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement
import Langlands.Automorphic.GroupSchemePositiveQuotientTestLiftStatement
import Langlands.Analysis.OperatorIdeals

/-! # Trace class for quotient tests on the canonical cuspidal Hilbert space -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints PositiveRealTorus

section IntegratedAction

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)

local notation "S" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG

/-- Integrate the canonical cuspidal action against a weight on the norm-one group with
its Haar measure. This is the action of a weight on the quotient by the positive split
centre, using its norm-one identification. -/
def canonicalNormOneCuspidalIntegratedAction (f : normOneSubgroup F G → ℂ)
    (hf : Integrable f Measure.haar) : S →L[ℂ] S := by
  letI := canonical_finiteIndex F G hG
  letI := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
  letI : CompleteSpace S :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG).completeSpace_coe
  let hq := canonicalSubgroup_eq_imageSubgroup F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hs := isSplitComponent_canonicalComponent F G
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let π := (canonicalFullAEL2CuspidalBoundedRightAction F G hPD hG).comp
    (normOneSubgroup F G).subtype
  refine integratedIsometricAction Measure.haar π (fun n x => ?_) (fun x => ?_) f hf
  · exact norm_quotientFullAEL2CuspidalBoundedRightAction F G hPD hG hq hi
      hs.1.2 hs.1.1.1 hInv n x
  · have hcont : Continuous (fun n : normOneSubgroup F G => π n x) :=
      (quotientFullAEL2CuspidalOrbitMap F G hPD hG hq hi hs.1.2 hs.1.1.1 hInv
        x).continuous.comp continuous_subtype_val
    have : SecondCountableTopologyEither (normOneSubgroup F G) S :=
      secondCountableTopologyEither_of_left _ _
    exact hcont.stronglyMeasurable.aestronglyMeasurable

end IntegratedAction

/-- The trace-class assertion of Getz–Hahn Theorem 9.1.2 on the canonical quotient:
every smooth compactly supported test on `A_G \ G(𝔸_F)` acts on its cuspidal
Hilbert space by a trace-class operator. The split presentation specifies the
pullback used to test smoothness. -/
def GroupSchemeCanonicalCuspidalTraceClassStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (I : Type) [Fintype I]
    (e : (canonicalTorus F G).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (f : C_c(normOneSubgroup F G, ℂ)),
    letI := canonical_finiteIndex F G hG
    letI : CompleteSpace (canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG) :=
      (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG).completeSpace_coe
    IsPositiveQuotientTestFunction F G (canonicalTorus F G) (canonicalComponent F G)
      (canonical_characterRestrict_injective F G centralSplitTorusCharacter hG) I e
      (isSplitComponent_canonicalComponent F G).1.2 f →
      IsTraceClass (canonicalNormOneCuspidalIntegratedAction F G hPD hG f
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport))

end Langlands.Global.RestrictionSplitCentre
