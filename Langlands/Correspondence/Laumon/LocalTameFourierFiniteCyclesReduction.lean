import Langlands.Correspondence.Laumon.LocalTameFourierNearbyReductionProof
import Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof
import Langlands.Correspondence.Laumon.StationaryPhaseProof
import Langlands.Correspondence.Laumon.TameFourierInfinityNearbyVanishingProof
import Langlands.Correspondence.Laumon.LocalFourierTrivialZeroInfinity
import Langlands.Correspondence.Laumon.LocalFourierTrivialInfinityZero
import Langlands.Correspondence.Laumon.LocalFourierTrivialInfinityVanishing
import Langlands.Correspondence.Laumon.LocalFourierKummerZeroInfinity
import Langlands.Correspondence.Laumon.LocalFourierKummerInfinityZero
import Langlands.Correspondence.Laumon.LocalFourierTameInfinityVanishing

/-!
# The tame character formulas from the finite vanishing cycles

Laumon's Proposition (2.5.3.1) computes the local Fourier transforms of the trivial line and of
the Kummer lines. This module takes one hypothesis, `FourierFiniteVanishingCyclesStatement`: the
finite vanishing-cycles package for Laumon's Proposition (2.3.2.1)(i)–(iii) at a finite target
point. For perverse input it asserts the concentration of both vanishing-cycles stalks in degree
`−1`. It provides compatible systems of vanishing-cycles maps on the strict finite chart and on
the trait, for which the vanishing cycles of the shifted kernel are zero on `A × s̄`, and the
restriction from the vanishing cycles of the transform to the stalk of the vanishing cycles of
the kernel at `(∞, s̄)` is an isomorphism of complexes. That isomorphism is equivariant for the
arithmetic Galois group of the trait and natural in the input. The two `(∞,0')` formulas use
these compatible systems and this equivariant stalk comparison at the target point `0`. The
module does not prove the hypothesis. The other inputs are the theorems
`localFourierChartComparison_proof` (Lemme (2.4.2.1)), `fourierInfinityStationaryPhase` and
`tameFourierInfinityNearbyVanishing`.

`localFourierTameNearbyCharacter_of_finiteVanishingCycles` proves the six formulas on the
canonical nearby stalks (`LocalFourierTameNearbyCharacterStatement`), and
`localFourierTameFiniteCyclesReduction` proves `LocalFourierTameFiniteCyclesReductionStatement`:
`FourierFiniteVanishingCyclesStatement` implies `LocalFourierTameCharacterStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- Laumon's Proposition (2.5.3.1) for every compatible local Fourier system, conditional on
`FourierFiniteVanishingCyclesStatement`, the finite vanishing-cycles package for Proposition
(2.3.2.1)(i)–(iii). Given its concentration and support conditions, its compatible
vanishing-cycles systems and its equivariant, natural comparison of the vanishing cycles of the
transform at a finite target point with those of the kernel at infinity, the six formulas for
the trivial line and the nontrivial Kummer lines hold. -/
def LocalFourierTameFiniteCyclesReductionStatement : Prop :=
  FourierFiniteVanishingCyclesStatement.{u} → LocalFourierTameCharacterStatement.{u}

/-- The six tame character formulas on the canonical nearby stalks, given the finite
vanishing-cycles package `FourierFiniteVanishingCyclesStatement` (Proposition (2.3.2.1)(i)–(iii)).
Only the two `(∞,0')` formulas use it, through its compatible vanishing-cycles systems and its
equivariant stalk comparison at the target point `0`. The chart comparison (Lemme (2.4.2.1)),
the stationary phase at `∞'` and the tame vanishing at `∞` are the Library's theorems. -/
theorem localFourierTameNearbyCharacter_of_finiteVanishingCycles
    (hFin : FourierFiniteVanishingCyclesStatement.{u}) :
    LocalFourierTameNearbyCharacterStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  exact
    ⟨⟨localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic ℓ
          localFourierChartComparison_proof ψ hψ,
        localFourierTrivialInfinityZero_isEquivariantlyIsomorphic k ℓ
          localFourierChartComparison_proof hFin ψ hψ,
        isZero_localFourierNearbyStalk_unit_infinityInfinity ℓ
          localFourierChartComparison_proof fourierInfinityStationaryPhase ψ hψ⟩,
      fun n _ _ hζ₀ χ hχ =>
        ⟨localFourierKummerZeroInfinity_isEquivariantlyIsomorphic ℓ n hζ₀
            localFourierChartComparison_proof ψ hψ χ hχ,
          localFourierKummerInfinityZero_isEquivariantlyIsomorphic k ℓ n hζ₀
            localFourierChartComparison_proof hFin ψ χ hχ,
          isZero_localFourierNearbyStalk_kummer_infinityInfinity k ℓ n hζ₀ χ ψ
            tameFourierInfinityNearbyVanishing hχ hψ⟩⟩

/-- **Laumon (2.5.3.1)** for every compatible local Fourier system, given the finite
vanishing-cycles package `FourierFiniteVanishingCyclesStatement`: the nearby formulas of
`localFourierTameNearbyCharacter_of_finiteVanishingCycles` transported by
`localFourierTameNearbyReduction`. -/
theorem localFourierTameFiniteCyclesReduction :
    LocalFourierTameFiniteCyclesReductionStatement.{u} := fun hFin =>
  localFourierTameNearbyReduction (localFourierTameNearbyCharacter_of_finiteVanishingCycles hFin)

end Langlands.Henniart.Laumon
