import Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionProof
import Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityReduction

/-!
# The value at zero from elliptic orbital germs on inner forms: proof

This module proves `InnerFormEllipticGermIdentityStatement`: if two Schwartz–Bruhat tests on the
Lie algebras of a split central simple algebra `A` of degree `n` and of `B ≅ M_m(D)` of the same
degree have equal orbital integrals far along matching elliptic rays, then
`f_A(0) = (-1)^(n-m) f_B(0)`.

The theorem `innerFormEllipticGermIdentityReduction` derives this comparison from
`LieAlgebraEulerPoincareFunctionStatement`, the existence of Euler–Poincaré functions on the Lie
algebras of the inner forms of `GL_n`, and `lieAlgebraEulerPoincareFunction` proves that statement.
-/

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

/-- **The identity germ comparison on inner forms of `GL_n`.** Equality of the orbital integrals
of two tests far along matching elliptic rays forces `f_A(0) = (-1)^{n-m} f_B(0)`. -/
theorem innerFormEllipticGermIdentity : InnerFormEllipticGermIdentityStatement.{u} :=
  innerFormEllipticGermIdentityReduction EulerPoincare.lieAlgebraEulerPoincareFunction

end Langlands.HarmonicAnalysis.UnitConjugation
