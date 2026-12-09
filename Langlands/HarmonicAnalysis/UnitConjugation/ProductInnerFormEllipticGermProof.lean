import Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionProof
import Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermReduction

/-!
# The value at zero from regular orbital integrals on products of inner forms, proof

This module proves `ProductInnerFormEllipticGermIdentityStatement`
(`productInnerFormEllipticGermIdentity`): for finitely many pairs consisting of a split algebra
`M_{n_i}(K_i)` and an inner form `M_{m_i}(D_i)` of reduced degree `n_i`, two Schwartz–Bruhat
functions on the products whose orbital integrals agree at the regular points near zero of a
common product of elliptic tori satisfy `f_A(0) = (∏ i, (-1)^{n_i - m_i}) f_B(0)`.

It composes three theorems: `lieAlgebraEulerPoincareFunction` (Euler–Poincaré functions on the
Lie algebras of the inner forms of `GL_n`), `innerFormEllipticGermIdentityReduction` (the
one-factor comparison from Euler–Poincaré functions) and
`productInnerFormEllipticGermIdentity_of_single` (the finite-product comparison from the
one-factor comparison).
-/

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

/-- **The value at zero from regular orbital integrals on finite products of inner forms of
`GL_n`.** If the orbital integrals of `f_A` on `∏ᵢ M_{nᵢ}(Kᵢ)` and of `f_B` on `∏ᵢ M_{mᵢ}(Dᵢ)`
agree at all regular points near zero of a common product of elliptic tori, then
`f_A(0) = (∏ᵢ (-1)^{nᵢ - mᵢ}) f_B(0)`. -/
theorem productInnerFormEllipticGermIdentity :
    ProductInnerFormEllipticGermIdentityStatement.{u} :=
  productInnerFormEllipticGermIdentity_of_single
    (innerFormEllipticGermIdentityReduction EulerPoincare.lieAlgebraEulerPoincareFunction)

end Langlands.HarmonicAnalysis.UnitConjugation
