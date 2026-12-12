import Langlands.BaseChange.Unitary.SimilitudeElementaryMatchingReduction
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription
import Langlands.BaseChange.Unitary.SimilitudeHaarUnimodularProof
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalIntegrabilityProof

/-! # Labesse's matching of elementary functions for unramified unitary similitudes

Proof of `UnramifiedSimilitudeRegularElementaryMatching`: on regular semisimple stable
classes, the ordinary and twisted elementary functions of a positive parameter of exact
cyclic norm have matching stable orbital integrals (Labesse, Duke Math. J. 61 (1990),
Lemmas 1–2 and Proposition 3, pp. 521–522). The matching is reduced in
`SimilitudeElementaryMatchingReduction` to the description of the regular classes, the
unimodularity of the two similitude groups and the convergence of regular orbital integrals,
all three of which are proved in the Library. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v z w a b r c d e

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- Labesse's matching of elementary functions on regular semisimple stable classes for
unramified unitary similitude groups. -/
theorem unramifiedSimilitudeRegularElementaryMatching
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeRegularElementaryMatching.{u, v, z, w, a, b, r, c, d, e} D :=
  unramifiedSimilitudeRegularElementaryMatchingReduction D
    (unramifiedSimilitudeRegularClassDescription D) (unramifiedSimilitudeHaarUnimodular D)
    (unramifiedSimilitudeRegularOrbitalIntegrability D)

end Langlands.BaseChange.Unitary
