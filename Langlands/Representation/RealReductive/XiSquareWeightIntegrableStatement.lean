import Langlands.Representation.RealReductive.SphericalFunction

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup]

/-- **Integrability of `Ξ² (1 + σ)^{-r}` on `⁰G`** (derived: Harish-Chandra 1966, Lemma 11,
p. 16, proves the integrability for some `r ≥ 0` on a connected group in the setting of his
§7, p. 15; the Markdown sketches the transfer to `⁰G`). For every choice of Iwasawa
coordinates and every Haar measure `μ` on `⁰G` there is `r₀` such that
`g ↦ Ξ(g)² (1 + σ(g))^{-r}` is `μ`-integrable on `⁰G` for every `r ≥ r₀`. -/
def XiSquareWeightIntegrableStatement [BorelSpace R.zeroGroup] : Prop :=
  ∀ (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
    Integrable (fun g : R.zeroGroup =>
      RealReductiveGroup.sphericalXi dI (g : G) ^ 2 * (1 + R.cartanLength (g : G)) ^ (-r)) μ

end Langlands.RealReductive
