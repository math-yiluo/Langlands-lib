import Langlands.Global.Factors.CuspidalInducingDataRigidityReduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-!
# Rigidity of cuspidal inducing data from unramified local components

Jacquet–Shalika (1981), *Euler products II*, Theorem (4.4), in the form of
Getz–Hahn (2024), Theorem 10.7.2: two lists of cuspidal realizations whose
normalized block inductions share a spherical subquotient at almost all finite
places agree up to a permutation, with multiplicities.

The proof applies `cuspidalInducingDataRigidity_of_constituentRecovery`, which
passes from the common spherical subquotient to equal Euler polynomials of the
summed spectral systems, to the Euler-polynomial recovery conjunct of
`Automorphic.Unramified.cuspidalSpectralRigidity`.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Rigidity of cuspidal inducing data** (Jacquet–Shalika 1981 II, Theorem (4.4);
Getz–Hahn 2024, Theorem 10.7.2). The reduction
`cuspidalInducingDataRigidity_of_constituentRecovery` applied to the third conjunct,
`CuspidalEulerConstituentRecoveryStatement`, of the proved cuspidal spectral rigidity
`Automorphic.Unramified.cuspidalSpectralRigidity`, both at the universes `u` and `uQ`. -/
theorem cuspidalInducingDataRigidity : CuspidalInducingDataRigidityStatement.{u, uQ} :=
  cuspidalInducingDataRigidity_of_constituentRecovery.{u, uQ}
    Automorphic.Unramified.cuspidalSpectralRigidity.{u, uQ}.2.2

end Langlands.Global
