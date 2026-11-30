import Langlands.BaseChange.TwistedTemperedOrbitalDensityReduction
import Langlands.BaseChange.TwoBlockTwistedOrbitalDescent
import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationProof

/-! # Twisted tempered orbital density for cyclic base change of `GL_n`

See `TwistedTemperedOrbitalDensity.md`.
-/

namespace Langlands.BaseChange

open Langlands.TraceFormula

universe u v uW

/-- Arthur–Clozel, Chapter 1, Proposition 2.7 over a nonarchimedean local field of
characteristic zero: a Schwartz–Bruhat function on `GL_n(E)` whose twisted traces vanish on
all irreducible admissible tempered representations has vanishing σ-orbital integrals at all
σ-regular elements. -/
theorem twistedTemperedOrbitalDensity : TwistedTemperedOrbitalDensityStatement.{u, v, uW} :=
  twistedTemperedOrbitalDensity_of_localization_of_descent
    generalLinearWeilAdelicLocalization twoBlockTwistedOrbitalDescent

end Langlands.BaseChange
