import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction
import Langlands.BaseChange.DiscreteSeriesSigmaLiftProof
import Langlands.BaseChange.SigmaLiftSelfPairLFactor
import Langlands.BaseChange.CuspidalSigmaLiftExistenceProof

/-!
# Restricted cyclic weak lifting outside the non-split twist-stable case

The two-place reduction applied to the three local σ-lift theorems.
-/

namespace Langlands.Automorphic.Unramified

universe uF uE uV uW

/-- Restricted Arthur–Clozel III.4.2(a) outside the non-split twist-stable case: for a Galois
extension `E/F` of CM fields of prime degree and a Hecke character `η` of `F` with norm kernel
`E`, a cuspidal realization over `F` with unitary central character, supercuspidal at a finite
place `v ≠ c(v)` and at `c(v)` and not in the non-split twist-stable case for `η` there, has a
weak base change to `E` given by unitary cuspidal isobaric data. The statement's hypotheses
that the realization is not isomorphic to its determinant twist by `η` and that it is a weak
automorphic induction of a unitary Hecke character are not used. -/
theorem restrictedCyclicPrimeIsobaricLiftSplitOrUnstable :
    RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW} :=
  restrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction.{uF, uE, uV, uW}
    Langlands.BaseChange.discreteSeriesSigmaLift.{uF, uF, uF, uW}
    Langlands.BaseChange.sigmaLiftSelfPairLFactor.{uF, uF, uF, uW}
    Langlands.BaseChange.cuspidalSigmaLiftExistence.{uF, uF, uF, uW}

end Langlands.Automorphic.Unramified
