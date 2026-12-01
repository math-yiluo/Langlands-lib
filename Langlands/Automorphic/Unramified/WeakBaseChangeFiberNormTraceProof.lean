import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReduction

/-! # Equal local traces on norm determinants in a fibre of weak base change

Two cuspidal realizations over `F` with a common weak base change to the cyclic extension `E`
have equal local traces, for every Haar measure, on Schwartz–Bruhat functions supported where
the determinant is a norm from `E`. The proof applies the conditional fibre argument
`weakBaseChangeFiberNormTraceReduction` to the cyclic cuspidal fibre theorem
`cyclicCuspidalFiber` (Arthur–Clozel 1989, Chapter 3, Theorem 3.1).
-/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

/-- **Arthur–Clozel 1989, Chapter 1, §6.3(b).** In a fibre of weak base change for a cyclic
extension, the local components at a finite place have equal traces on test functions supported
on norm determinants. -/
theorem weakBaseChangeFiberNormTrace : WeakBaseChangeFiberNormTraceStatement.{uF, uE, uV, uW} :=
  weakBaseChangeFiberNormTraceReduction.{uF, uE, uV, uW} cyclicCuspidalFiber.{uF, uE, uV, uV}

end Langlands.Automorphic.Unramified
