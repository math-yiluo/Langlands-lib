import Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingReduction
import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction
import Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof
import Langlands.BaseChange.InducedKappaTwistedTraceDecompositionProof

/-!
# Nonvanishing of induced `κ`-twisted characters on the regular set

For a nonarchimedean local field `F` of characteristic zero, the `κ`-twisted trace
`φ ↦ tr(i(π)(φ) ∘ A)` of a normalized parabolic induction of `κ`-stable irreducible admissible
representations, with its induced operator `A`, is nonzero on some Schwartz–Bruhat function
supported in the regular semisimple set, for every Haar measure. Henniart–Lemaire (2010), 4.10,
use this nonvanishing for a `κ`-lift of a generic unitary representation.

This module proves `InducedKappaTwistedCharacterNonvanishingStatement` by applying
`inducedKappaTwistedCharacterNonvanishingFromInputs` to the local integrability of `κ`-twisted
characters, obtained from `determinantPreimageCharacterLocalIntegrability` through
`kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage`, and to
`inducedKappaTwistedTraceDecomposition`. See the paired Markdown.
-/

set_option autoImplicit false

namespace Langlands.BaseChange

universe u uV

/-- The local integrability of `κ`-twisted characters of `GL_n(F)` in every rank implies it in
every positive rank. -/
theorem kappaTwistedCharacterPositiveRankLocalIntegrability_of_all
    (h : KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}) :
    KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, uV} :=
  fun F _ _ _ _ _ n _ κ => h F n κ

/-- For a nonarchimedean local field `F` of characteristic zero,
`n > 0`, a block shape of `n`, a continuous `κ : Fˣ →* Circle` and irreducible admissible
representations of the blocks with `κ`-intertwiners, the `κ`-twisted trace of the normalized
product induction with its induced operator is nonzero on some Schwartz–Bruhat function supported
in the regular semisimple set, for every Haar measure on `GL_n(F)`. -/
theorem inducedKappaTwistedCharacterNonvanishing :
    InducedKappaTwistedCharacterNonvanishingStatement.{u, uV} :=
  inducedKappaTwistedCharacterNonvanishingFromInputs.{u, uV}
    (kappaTwistedCharacterPositiveRankLocalIntegrability_of_all.{u, max u uV}
      (kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage.{u, max u uV}
        determinantPreimageCharacterLocalIntegrability.{u, max u uV}))
    inducedKappaTwistedTraceDecomposition.{u, uV}

end Langlands.BaseChange
