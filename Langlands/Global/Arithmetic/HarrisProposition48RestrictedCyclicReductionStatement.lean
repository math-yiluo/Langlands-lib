import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchStatement
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessStatement
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedStatement

/-!
# Reductions of Proposition 4.8 with the restricted cyclic inputs

New forms of three reductions of Harris (1998), Proposition 4.8, under condition (4.12), with
Harris's Theorem 1.2 with multiplicity and for spaced data:

* `Proposition48RestrictedCyclicReductionStatement`, of
  `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement`;
* `Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement`, of
  `Proposition48ExactStabilizerMultiplicityReductionStatement` (the form with B5);
* `Proposition48AuxiliaryRestrictedCyclicReductionStatement`, of
  `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement`.

In each, regular cyclic induction (B2), cyclic stable descent (B1) and the tower comparison
of Hecke components (B6) are replaced by their restricted forms, the distinctness statement
and the three branch statements by their new forms, and the regular orbit lift (B3) and
Arthur–Clozel III.4.2(c) (`CyclicPrimeIsobaricBaseChangeStatement`) are removed. The other
inputs and the conclusions are unchanged. Proposition definitions only.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic Langlands.Automorphic.Unramified
open Langlands.GaloisRepresentation LocalFactor.CommonClosure

/-- `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` with the restricted
cyclic inputs: the restricted distinctness statement, prime branch and singleton branch,
restricted regular cyclic induction, restricted cyclic stable descent and the restricted
tower comparison of Hecke components in the places of the published ones, and without the
regular orbit lift and Arthur–Clozel III.4.2(c). The twenty inputs imply
`Proposition48ExactStabilizerSpacedStatement`. -/
def Proposition48RestrictedCyclicReductionStatement : Prop :=
  (Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV} ∧
    Proposition48AuxiliaryParityNormalizationStatement.{uF} ∧
    Proposition48AuxiliaryParityUntwistStatement.{uF, uV} ∧
    Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV} ∧
    Proposition48MackeyStepStatement.{uF} ∧
    Proposition48ExactStabilizerMackeyInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerParityInheritanceStatement.{uF} ∧
    Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV} ∧
    Proposition48RestrictedCyclicPrimeBranchStatement.{uF, uV} ∧
    Proposition48RestrictedCyclicSingletonBranchStatement.{uF, uV} ∧
    Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} ∧
    CuspidalSpectralRigidityStatement.{0, uV} ∧
    Proposition48IsobaricInvarianceStatement.{uV} ∧
    RestrictedCyclicRegularInductionStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicStableDescentStatement.{0, 0, uV, uV} ∧
    CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV} ∧
    RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} ∧
    CuspidalComplexParameterBridgeTCStatement.{0}) →
  Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}

/-- `Proposition48ExactStabilizerMultiplicityReductionStatement` (the form with the
supercuspidal descent B5) with the restricted cyclic inputs: the same substitutions and
removals as in `Proposition48RestrictedCyclicReductionStatement`, with the singleton branch
`Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement` and with
`CyclicWeakBaseChangeSupercuspidalStatement` in the place of its restricted form. The twenty
inputs imply `Proposition48ExactStabilizerSpacedStatement`. -/
def Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement : Prop :=
  (Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV} ∧
    Proposition48AuxiliaryParityNormalizationStatement.{uF} ∧
    Proposition48AuxiliaryParityUntwistStatement.{uF, uV} ∧
    Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV} ∧
    Proposition48MackeyStepStatement.{uF} ∧
    Proposition48ExactStabilizerMackeyInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerParityInheritanceStatement.{uF} ∧
    Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV} ∧
    Proposition48RestrictedCyclicPrimeBranchStatement.{uF, uV} ∧
    Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement.{uF, uV} ∧
    Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} ∧
    CuspidalSpectralRigidityStatement.{0, uV} ∧
    Proposition48IsobaricInvarianceStatement.{uV} ∧
    RestrictedCyclicRegularInductionStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicStableDescentStatement.{0, 0, uV, uV} ∧
    CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV} ∧
    CyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV} ∧
    RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} ∧
    CuspidalComplexParameterBridgeTCStatement.{0}) →
  Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}

/-- `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement` with the
restricted cyclic inputs: the twenty inputs of `Proposition48RestrictedCyclicReductionStatement`
imply Proposition 4.8 for the one-place problems with condition (4.12), even real degree and
weights at distance at least two (`Proposition48AuxiliaryExactStabilizerSpacedStatement`). -/
def Proposition48AuxiliaryRestrictedCyclicReductionStatement : Prop :=
  (Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV} ∧
    Proposition48AuxiliaryParityNormalizationStatement.{uF} ∧
    Proposition48AuxiliaryParityUntwistStatement.{uF, uV} ∧
    Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV} ∧
    Proposition48MackeyStepStatement.{uF} ∧
    Proposition48ExactStabilizerMackeyInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerParityInheritanceStatement.{uF} ∧
    Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV} ∧
    Proposition48RestrictedCyclicPrimeBranchStatement.{uF, uV} ∧
    Proposition48RestrictedCyclicSingletonBranchStatement.{uF, uV} ∧
    Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} ∧
    CuspidalSpectralRigidityStatement.{0, uV} ∧
    Proposition48IsobaricInvarianceStatement.{uV} ∧
    RestrictedCyclicRegularInductionStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicStableDescentStatement.{0, 0, uV, uV} ∧
    CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV} ∧
    RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} ∧
    CuspidalComplexParameterBridgeTCStatement.{0}) →
  Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}

end Langlands.Global.Harris
