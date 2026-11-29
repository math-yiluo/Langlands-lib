import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Automorphic.GroupSchemeRestrictionFullAEL2Continuity
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Isotypic decomposition on the canonical cuspidal `L²` space -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Analysis Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints PositiveRealTorus

section Action

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)

local notation "S" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG

/-- The bounded right action on the cuspidal subspace of the canonical quotient. -/
def canonicalFullAEL2CuspidalBoundedRightAction : AdelicGroupPoints F G →* (S →L[ℂ] S) :=
  letI := canonical_finiteIndex F G hG
  letI := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
  quotientFullAEL2CuspidalBoundedRightAction F G hPD hG
    (canonicalSubgroup_eq_imageSubgroup F G)
    (canonical_characterRestrict_injective F G centralSplitTorusCharacter hG)
    (isSplitComponent_canonicalComponent F G).1.2
    (isSplitComponent_canonicalComponent F G).1.1.1
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG)

/-- Forgetting boundedness gives the action of the canonical cuspidal subrepresentation. -/
theorem canonicalFullAEL2CuspidalBoundedRightAction_apply
    (g : AdelicGroupPoints F G) (x : S) :
    canonicalFullAEL2CuspidalBoundedRightAction F G hPD hG g x =
      (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter hPD hG).toRepresentation
        g x :=
  rfl

end Action

/-- Compactness of the integrated action on the positive-torus model yields the
irreducible and isotypic Hilbert sums on the canonical cuspidal space. -/
def GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (I : Type) [Fintype I]
    (e : (canonicalTorus F G).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I),
    letI := canonical_finiteIndex F G hG
    letI := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
    let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
    letI : CompleteSpace S :=
      (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG).completeSpace_coe
    let π := canonicalFullAEL2CuspidalBoundedRightAction F G hPD hG
    (∀ (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f Measure.haar),
      IsCompactOperator (fullAEL2CuspidalIntegratedAction F G hPD hG
        (canonicalTorus F G) (canonicalComponent F G)
        (canonical_characterRestrict_injective F G centralSplitTorusCharacter hG) I e
        (isSplitComponent_canonicalComponent F G).1.2 Measure.haar f hf)) →
    ∃ (A : Set (Submodule ℂ S)) (hA : ∀ P ∈ A, IsIrreducibleInvariantSubspace π P),
      IsHilbertSum ℂ (fun P : A => ↥P.val) (fun P => P.val.subtypeₗᵢ) ∧
      UnitaryIsotypicHilbertSum π hA

end Langlands.Global.RestrictionSplitCentre
