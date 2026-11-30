import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction

/-!
# Twisted traces are detected by σ-regularly supported test functions

For a nonarchimedean local field `F` of characteristic zero, a cyclic `F`-algebra `E` of group
`⟨σ⟩` and an irreducible admissible representation `τ` of `GL_n(E)` with an isomorphism `A` of
`τ` onto `τ^σ`, some Schwartz–Bruhat function supported in the σ-regular set has nonzero twisted
trace `tr(τ(φ) ∘ A)` (Henniart–Lemaire 2011, II.2.8; Arthur–Clozel 1989, Chapter 1,
Proposition 2.2). The theorem `twistedTraceRegularNonvanishing` proves
`TwistedTraceRegularNonvanishingStatement` from the local integrability of twisted characters
(`twistedCharacterLocalIntegrability`) by the implication
`twistedTraceRegularNonvanishingFromLocalIntegrability`. See the paired Markdown.
-/

namespace Langlands.BaseChange

/-- **Twisted traces are detected by σ-regularly supported test functions**
(Henniart–Lemaire 2011, II.2.8; Arthur–Clozel 1989, Chapter 1, Proposition 2.2 and Lemma 6.3).
For every irreducible admissible representation `τ` of `GL_n(E)`, `E` a cyclic algebra over a
nonarchimedean local field of characteristic zero, every isomorphism `A` of `τ` onto `τ^σ` and
every Haar measure, some Schwartz–Bruhat function supported in the σ-regular set has
`tr(τ(φ) ∘ A) ≠ 0`. -/
theorem twistedTraceRegularNonvanishing.{u, v, uW} :
    TwistedTraceRegularNonvanishingStatement.{u, v, uW} :=
  twistedTraceRegularNonvanishingFromLocalIntegrability twistedCharacterLocalIntegrability

end Langlands.BaseChange
