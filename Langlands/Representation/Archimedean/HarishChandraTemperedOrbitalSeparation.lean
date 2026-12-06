import Langlands.Representation.Archimedean.HarishChandraRegularOrbitalMeasure
import Langlands.Representation.Archimedean.HarishChandraTemperedCharacterDensity

/-! # Tempered characters determine regular orbital integrals on groups with compact centre -/

noncomputable section

open MeasureTheory
open Langlands.Analysis
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE uH uG

/-- The non-stable analogue of Shelstad (1979), Lemma 5.3, used in Bouaziz (1994),
Corollary 3.3.2(c), on the whole group in the compact-centre case. If every irreducible
tempered character, for the chosen maximal compact subgroup and Haar measure, vanishes on a
smooth compactly supported test, then all regular orbital integrals of the test vanish. -/
def HarishChandraTemperedOrbitalSeparationStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type uG) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G],
    IsHarishChandraClass (G := G) I → IsCompact (Subgroup.center G : Set G) →
    ∀ (K : Subgroup G), IsCompact (K : Set G) →
      (∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) →
      ∀ (μ : Measure G) [μ.IsHaarMeasure] (f : ManifoldTestFunction I G),
        (∀ D : ManifoldTestFunction I G →ₗ[ℂ] ℂ, IsTemperedCharacter I K μ D → D f = 0) →
        HasVanishingRegularOrbitalIntegrals I f

end Langlands.Archimedean
