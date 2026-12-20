import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerSpacedUniverseZeroStatement
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerAuxiliaryRankOneProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryParityNormalizationProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryParityUntwistProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParameterUntwistProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyStepProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMackeyProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParityInheritanceProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48IsobaricInvarianceProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicWeakInductionSupercuspidalProof
import Langlands.Automorphic.Unramified.CyclicSupercuspidalDescentPairOrders
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof
import Langlands.Automorphic.CuspidalComplexParameterBridgeProof
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentProof
import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatching
import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesProof
import Langlands.Galois.GaloisSemisimplificationProof
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityUniverseZeroProof

/-! # Harris's Proposition 4.8 with exact stabilizers and spaced weights

The geometric multiplicity result gives Harris's Theorem 1.2 with multiplicity
by a cyclotomic twist and semisimplification. Cyclic induction at two non-split places
supplies the restricted induction step at a place and its complex conjugate.
Restricted cyclic stable descent
follows from the local matching of cusp forms for a stable supercuspidal representation.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
  (harrisEvenGeometricMultiplicityUniverseZero)

/-- Harris's Proposition 4.8 for exact stabilizers, even real degree and spaced weights. -/
theorem proposition48ExactStabilizerSpaced :
    Proposition48ExactStabilizerSpacedUniverseZeroStatement.{uF, uV} :=
  proposition48RestrictedCyclicReduction.{uF, uV}
    ⟨proposition48ExactStabilizerAuxiliaryRankOne.{uF, uV},
      proposition48AuxiliaryParityNormalization.{uF},
      proposition48AuxiliaryParityUntwist.{uF, uV},
      proposition48ExactStabilizerParameterUntwist.{uF, uV},
      proposition48MackeyStep.{uF},
      proposition48ExactStabilizerMackeyInheritance.{uF},
      proposition48ExactStabilizerParityInheritance.{uF},
      proposition48RestrictedCyclicDistinctness.{uF, uV},
      proposition48RestrictedCyclicPrimeBranch.{uF, uV},
      proposition48RestrictedCyclicSingletonBranch.{uF, uV},
      harris1998Multiplicity_of_evenGeometric.{0, uV, uV}
        harrisEvenGeometricMultiplicityUniverseZero.{uV, uV}
        galoisSemisimplification.{0, 0, uV},
      cuspidalSpectralRigidity.{0, uV},
      proposition48IsobaricInvariance.{uV},
      Langlands.TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces.{0, 0, uV, uV}
        Langlands.TraceFormula.cyclicRegularInductionAtNonsplitPlaces.{0, 0, uV, uV},
      restrictedCyclicStableDescentReduction.{0, 0, uV, uV}
        Langlands.BaseChange.twistedSupercuspidalCuspFormMatching.{0, 0, 0},
      cyclicWeakInductionSupercuspidal.{0, 0, uV, uV},
      restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders.{0, 0, uV, uV},
      restrictedTowerBaseChangeHeckeComponent.{0, 0, uV, uV},
      restrictedCyclicWeakBaseChangeComplexPlace.{0, 0, uV, uV},
      cuspidalComplexParameterBridgeTC.{0}⟩

end Langlands.Global.Harris
