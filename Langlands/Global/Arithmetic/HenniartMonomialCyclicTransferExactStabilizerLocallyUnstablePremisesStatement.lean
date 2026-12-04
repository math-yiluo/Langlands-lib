import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement
import Langlands.Galois.Harris1998MultiplicityStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement

/-! # Spaced monomial cyclic transfer with the auxiliary twist condition from named inputs -/

universe uK uW uP

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.Unramified

/-- The restricted inputs of the one-place spaced Proposition 4.8 and the split-or-unstable
lift imply spaced monomial cyclic transfer with the auxiliary no-local-self-twist
condition. -/
def HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesStatement : Prop :=
  Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP} →
  RestrictedCyclicRegularInductionStatement.{0, 0, uP, uP} →
  RestrictedCyclicStableDescentStatement.{0, 0, uP, uP} →
  RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uP, uP} →
  RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uP, uP} →
  RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{0, 0, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP}

end Langlands.Global
