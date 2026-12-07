import Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingReduction
import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction
import Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof

/-! # `κ`-twisted traces are detected by regularly supported test functions

Proof of `KappaTwistedTraceRegularNonvanishingStatement` (Henniart–Lemaire 2010, 2.7 and 4.10).
It composes two reductions. Local integrability of the characters of the subgroups `det⁻¹(N)` of
`GL_n(F)` (Harish-Chandra 1999, Theorem 16.3) gives, by Clifford theory for `det⁻¹(ker κ)`,
local integrability of `κ`-twisted characters of `GL_n(F)`. That in turn gives a regularly
supported test function with nonzero twisted trace. -/

namespace Langlands.BaseChange

universe u uV

/-- `κ`-twisted traces of irreducible admissible representations of `GL_n(F)` are detected by
regularly supported Schwartz–Bruhat functions, at independent universes of the field and of the
representation space. -/
theorem kappaTwistedTraceRegularNonvanishing :
    KappaTwistedTraceRegularNonvanishingStatement.{u, uV} :=
  kappaTwistedTraceRegularNonvanishingFromLocalIntegrability.{u, uV}
    (kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage.{u, uV}
      determinantPreimageCharacterLocalIntegrability.{u, uV})

end Langlands.BaseChange
