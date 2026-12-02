import Langlands.BaseChange.EllipticOrbitalCoefficientContinuityReduction
import Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayProof
import Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction
import Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof
import Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessProof

/-! # Elliptic orbital integrals of square-integrable coefficients of `GL_n`

Local boundedness and continuity at a regular elliptic element of the orbital integrals of the
coefficients of an irreducible square-integrable representation of `GL_n(F)`, assembled from the
rapid decay of such coefficients and the corresponding result for Harish-Chandra Schwartz
functions. -/

universe u uV

namespace Langlands.BaseChange

/-- Local boundedness and continuity at a regular elliptic `γ` of the orbital integrals over
`GL_n(F) / Z` of a coefficient of an irreducible square-integrable representation of `GL_n(F)`:
a weak form of the convergence and local regularity used in Clozel 1991, §3, proof of
Proposition 5 (ii). -/
theorem ellipticOrbitalCoefficientContinuity :
    EllipticOrbitalCoefficientContinuityStatement.{u, uV} :=
  ellipticOrbitalCoefficientContinuityReduction squareIntegrableCoefficientRapidDecay
    (ellipticSchwartzOrbitalContinuityReduction
      (ellipticSchwartzOrbitalUniformBoundReduction ellipticHeckeOrbitalLocalConstancy
        ellipticSchwartzOrbitalNearbyFiniteness))

end Langlands.BaseChange
