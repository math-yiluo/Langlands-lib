import Langlands.BaseChange.RegularNormTraceNonvanishingReduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# Nonzero ordinary traces on regularly supported norm tests

For a nonarchimedean local field `F` of characteristic zero and a cyclic `F`-algebra `E`, the
character of every irreducible admissible representation of `GL_n(F)` is nonzero on some
Schwartz–Bruhat function supported in the regular semisimple set, with orbital integrals
vanishing at the regular semisimple non-norms and with norm determinants on its support
(Harish-Chandra 1999, Theorem 16.3; Henniart–Lemaire 2011, II.6.7 and II.6.13). The theorem
`regularNormTraceNonvanishing` proves `RegularNormTraceNonvanishingStatement`. See the paired
Markdown.
-/

namespace Langlands.BaseChange

universe u v uV

/-- **Nonzero ordinary traces on regularly supported norm tests.** For a nonarchimedean local
field `F` of characteristic zero, a cyclic `F`-algebra `E` of group `⟨σ⟩` of order `l`, `0 < n`,
every irreducible admissible representation `π` of `GL_n(F)` and every Haar measure `μ`, the
character of `π` is nonzero on some Schwartz–Bruhat function supported in the regular
semisimple set, whose orbital integrals vanish at the regular semisimple non-norms and whose
support has norm determinants. Local integrability of ordinary characters is the degree-one,
identity-twist case of `twistedCharacterLocalIntegrability`
(`characterLocalIntegrability_of_twisted`), and
`regularNormTraceNonvanishingFromLocalIntegrability` turns it into the statement. -/
theorem regularNormTraceNonvanishing :
    RegularNormTraceNonvanishingStatement.{u, v, uV} :=
  regularNormTraceNonvanishingFromLocalIntegrability
    (characterLocalIntegrability_of_twisted twistedCharacterLocalIntegrability.{u, u, uV})

end Langlands.BaseChange
