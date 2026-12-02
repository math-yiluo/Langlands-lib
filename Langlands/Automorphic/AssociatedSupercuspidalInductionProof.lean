import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Automorphic.AssociatedGammaProof
import Langlands.Automorphic.CuspidalUnitaryContragredientExistenceProof
import Langlands.Automorphic.CuspidalContragredientPresentationExistenceProof
import Langlands.Automorphic.CuspidalContragredientLocalCompatibilityProof
import Langlands.Automorphic.Unramified.ContragredientAssociationProof
import Langlands.Correspondence.AutomorphicGammaRigidity
import Langlands.Representation.Classification.UnitaryGenericExhaustionProof
import Langlands.Representation.RankinSelberg.GenericLanglandsPairEpsilonFactorComparisonProof
import Langlands.Representation.RankinSelberg.SegmentHeadFactorProof
import Langlands.Representation.RankinSelberg.SupercuspidalEqualRankLFactorProof

/-!
# Henniart's Théorème 2.4 for weakly associated cuspidal representations

A proof of `AssociatedSupercuspidalInductionStatement`: Henniart (2000), Théorème 2.4. If an
irreducible unitary representation of the relative Weil group is weakly associated with a
cuspidal representation of unitary central character, then every irreducible admissible local
component at a finite place is the full normalized parabolic induction of unitarizable
supercuspidal representations.

The proof specializes the gamma comparison `associatedGamma` (Théorème 2.3) to the pair
formed with the actual cuspidal contragredient and applies the local pole argument
`localComponent_unitarySupercuspidalProduct_of_selfPairMatch` (Appendix A.1–A.3). See the
paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.Automorphic Langlands.Classification Langlands.RankinSelberg

universe u uV uP uQ

set_option maxHeartbeats 1000000 in
/-- **Henniart (2000), Théorème 2.4.** The gamma comparison `associatedGamma`, applied to the
original cuspidal representation and its actual cuspidal contragredient, gives the self-pair
gamma identity at the place. The local rigidity theorem
`localComponent_unitarySupercuspidalProduct_of_selfPairMatch` turns that identity into an
equivalence with a full induction of unitarizable supercuspidal representations. -/
theorem associatedSupercuspidalInduction :
    AssociatedSupercuspidalInductionStatement.{u, uV, uP, uQ} := by
  intro c hc F E _ _ _ _ _ _ _ r S T _hIrred hUnitary hCentral hAssociated P v hIr hAdm
  obtain ⟨Td, hTd, _⟩ := cuspidalUnitaryContragredientExistence F r T hCentral
  obtain ⟨Pd, hPd⟩ :=
    cuspidalContragredientPresentationExistence.{u, uQ, uQ} F r T Td hCentral hTd P
  obtain ⟨hIrD, hAdmD⟩ := hPd v
  obtain ⟨dualEquiv⟩ :=
    cuspidalContragredientLocalCompatibility F r T Td hTd P Pd v hIr hAdm hIrD hAdmD
  let A := (P.localComponent v).padicObject hIr hAdm
  let Ad := (Pd.localComponent v).padicObject hIrD hAdmD
  have hSmoothDual : Correspondence.IsSmoothDual (padicField v)
      ((P.localComponent v).padicClass hIr hAdm) ((Pd.localComponent v).padicClass hIrD hAdmD) :=
    ⟨A, Ad, rfl, rfl, ⟨dualEquiv.symm⟩⟩
  obtain ⟨w, e, ι, hι⟩ := exists_localWeilData (F := F) (E := E) hc v
  obtain ⟨eC, ε, hε⟩ := exists_localSystem.{u, uV} (padicField v)
  have hMatch := associatedSelfPairGammaMatch_of_actual_contragredient
    associatedGamma.{u, uV, uP, uQ, uV}
    (associatedContragredient.{u, uV, uP, uP}).2 hc
    (standardGlobalAdditiveCharacter F) (standardGlobalAdditiveCharacter_diagonal F)
    hTd hAssociated P Pd v hIr hAdm hIrD hAdmD w e ι hι (standardFiniteAdditiveComponent F v)
    (isCanonicalFiniteAdditiveComponent_standardFiniteAdditiveComponent F v) eC ε hε
  exact localComponent_unitarySupercuspidalProduct_of_selfPairMatch
    genericLanglandsPairEpsilonFactorComparison
    (unitaryGenericExhaustion (padicField v) (padicField v).canonicalTopologicalData)
    segmentHeadLFactor supercuspidalEqualRankLFactor ι hUnitary hCentral P hIr hAdm
    Ad hSmoothDual hMatch

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
