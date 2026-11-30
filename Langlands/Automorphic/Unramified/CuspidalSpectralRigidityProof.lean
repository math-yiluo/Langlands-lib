import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityLandauReduction
import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairPoleProof

/-! # Jacquet--Shalika cuspidal spectral rigidity

Trace independence of distinct full cuspidal classes and recovery of the
constituents, with multiplicities, from cofinite power traces or cofinite Euler
polynomials, over every number field (Jacquet--Shalika II, Theorems 4.1--4.2
and the numerical step of Theorem 4.4).
-/

set_option autoImplicit false

universe uF uV

namespace Langlands.Automorphic.Unramified

open Langlands.Global

/-- Independence and constituent recovery for supplied cuspidal spectral systems
over number fields: the first implication of the Landau reduction applied to
absolute convergence of cuspidal pair Euler products and to the pole profile of
completed cuspidal pair L-functions. -/
theorem cuspidalSpectralRigidity : CuspidalSpectralRigidityStatement.{uF, uV} :=
  (cuspidalSpectralRigidityLandauReduction.{uF, uV}
      cuspidalPairAbsoluteConvergence.{uF, uV}).1
    CuspidalPairPoles.cuspidalPairPole.{uF, uV}

end Langlands.Automorphic.Unramified
