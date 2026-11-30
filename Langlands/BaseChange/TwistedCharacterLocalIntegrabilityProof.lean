import Langlands.BaseChange.TwistedCharacter.CyclicDescendedDensityFromFourier
import Langlands.BaseChange.TwistedCharacter.LocalAlgebraCharacteristicHowe
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialStraighteningFromConjugators
import Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof

/-! # Local integrability of twisted characters over cyclic algebras -/

namespace Langlands.BaseChange

open HarmonicAnalysis UnitConjugation

/-- **Local integrability of twisted characters** (Clozel 1987, Theorem 1; Arthur–Clozel 1989,
Chapter 1, Proposition 2.2). Let `E` be a cyclic algebra of group `⟨σ⟩`, with its module
topology, over a nonarchimedean local field `F` of characteristic zero. For every irreducible
admissible complex representation `τ` of `GL_n(E)` and every given isomorphism `A` of `τ` onto
`τ^σ`, a single function `Θ : GL_n(E) → ℂ`, locally integrable for every Haar measure,
represents the twisted character `φ ↦ trace(τ(φ) ∘ A)`, and `Θ` is locally constant near every
σ-regular element. -/
theorem twistedCharacterLocalIntegrability.{u, v, uW} :
    TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} := by
  have hExp : UltrametricExponentialProductStraighteningStatement.{u, v} := by
    intro F _ _ _ A _ _ _ _
    exact exponentialStraighteningFromConjugators F A (smallExponentialConjugators F A)
  have hFourier : LieAlgebraFourierRegularityStatement.{u, v} :=
    lieAlgebraFourierRegularityReduction lieAlgebraHoweFiniteness
      lieAlgebraRegularOrbitalDensity lieAlgebraConjugationDomain regularOrbitalFourierRegularity
  exact twistedCharacterFromFourier hExp localAlgebraCharacteristicHoweData hFourier

end Langlands.BaseChange
