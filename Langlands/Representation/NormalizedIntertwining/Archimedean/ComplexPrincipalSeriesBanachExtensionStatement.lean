import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension

/-!
# Banach extensions for the principal series of `GL_n(ℂ)`

This module states, and does not prove, the property `PrincipalSeriesBanachExtension` for the
principal series of `GL_n(ℂ)` attached to a list of `n` complex characters: the Casselman–Wallach
extension of `(𝔤, K)`-intertwiners into smooth vectors of Banach representations, with a bound by
finitely many derivative norms on `U(n)`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean

universe uE

/-- For every list `ds` of `n` complex characters, the principal series
`principalSeries ℂ n (complexPositionCharacter ds)` (the standard module
`complexStandardModule n ds`) has the Banach extension property
`PrincipalSeriesBanachExtension` for Banach spaces in universe `uE`. -/
def ComplexPrincipalSeriesBanachExtensionStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData), ds.length = n →
    PrincipalSeriesBanachExtension.{uE} ℂ n (complexPositionCharacter ds)

end Langlands.NormalizedIntertwining.Archimedean
