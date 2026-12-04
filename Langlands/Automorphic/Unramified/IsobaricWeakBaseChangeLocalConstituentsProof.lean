import Langlands.Automorphic.Unramified.IsobaricFiniteLocalPairComparison
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangePairMatchingProof

/-! # Proof of the local constituent comparison under isobaric weak base change -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global.CuspidalPairFunctionalEquation

/-- At a finite place with a single place above it in a cyclic extension, equal local
constituent multisets of two unitary isobaric data with supercuspidal components give
equal local constituent multisets of their supplied weak base changes. -/
theorem isobaricWeakBaseChangeLocalConstituents :
    IsobaricWeakBaseChangeLocalConstituentsStatement.{uF, uE, uV, uW} :=
  isobaricWeakBaseChangeLocalConstituents_of_pairMatching
    isobaricWeakBaseChangePairMatching.{uF, uE, uV, uW, uV, uW, 0, 0, 0, 0}

end Langlands.Automorphic.Unramified
