import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Galois.Harris1998MultiplicityStatement
import Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement
import Langlands.Automorphic.Unramified.TowerBaseChangeHeckeComponentStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceStatement
import Langlands.Automorphic.Unramified.CyclicPrimeJointRankInductionStatement
import Langlands.Automorphic.AssociatedUniquenessStatement

/-!
# The spaced monomial cyclic transfer from its named premises

An implication with conclusion `HenniartMonomialCyclicTransferExactStabilizerStatement`.
Its premises are published statements of the literature: eight inputs of Harris's
Proposition 4.8 along the route through Theorem 1.2 with multiplicity, the joint rank
induction of Arthur–Clozel, Chapter III, §4, and the weak-equivalence rigidity of relative
Weil groups, which formalizes the variant of the Chebotarev density theorem invoked in
Henniart (2000), §2.2. Proposition definition only.
-/

noncomputable section

universe uK uW uP

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.Unramified

/-- The named premises with the weak-equivalence rigidity of relative Weil groups imply the
cyclic transfer of monomial associations for characters with the spaced exact-stabilizer
datum of Proposition 4.8. -/
def HenniartMonomialCyclicTransferExactStabilizerWeilRigidityPremisesStatement : Prop :=
  Harris.Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uK, uP} →
  Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP} →
  CyclicRegularInductionTCStatement.{0, 0, uP, uP} →
  CyclicRegularOrbitLiftTCStatement.{0, 0, uP, uP} →
  CyclicStableDescentTCStatement.{0, 0, uP, uP} →
  RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{0, 0, uP, uP} →
  TowerBaseChangeHeckeComponentTCStatement.{0, 0, uP, uP} →
  RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uP, uP} →
  CyclicPrimeJointRankInductionStatement.{0, 0, uP, uP} →
  Langlands.ClassFieldTheory.Global.RelativeWeilGroup.WeakEquivalenceRigidityStatement.{0, uW, uW} →
  HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}

end Langlands.Global
