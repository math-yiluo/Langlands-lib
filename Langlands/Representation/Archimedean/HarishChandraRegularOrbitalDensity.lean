import Langlands.Representation.Archimedean.HarishChandraRegularOrbitalMeasure
import Langlands.Representation.Archimedean.HarishChandraTemperedCharacterDensity

/-! # Weak density of regular orbital integrals on groups of the Harish-Chandra class -/

noncomputable section

open MeasureTheory
open Langlands.Analysis
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE uH uG

/-- Bouaziz (1994), Corollary 3.3.2(a), on the whole group. In a real Lie group of the
Harish-Chandra class, every invariant distribution vanishes on each smooth compactly supported
test whose integrals against all invariant measures on regular semisimple conjugacy classes
vanish. -/
def HarishChandraRegularOrbitalDensityStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type uG) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G],
    IsHarishChandraClass (G := G) I →
    ∀ (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ), IsConjugationInvariantDistribution I D →
      ∀ f : ManifoldTestFunction I G, HasVanishingRegularOrbitalIntegrals I f → D f = 0

end Langlands.Archimedean
