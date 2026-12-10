import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.Tempered

noncomputable section

open MeasureTheory
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- **Tempered characters on continuous `K`-finite functions of order zero** (derived: the
sources, Harish-Chandra 1966, Theorem 7 and its Corollary, pp. 38–39, Theorem 2, p. 20,
Theorem 9 and its Corollary, pp. 51–52, Theorem 10, pp. 52–53, and Lemma 11, p. 16, and
Wallach 1988, 8.1.2, p. 292, treat smooth integrands in their settings; the Markdown sketches
the derivation for this class). Let `τ` be an irreducible tempered representation whose split
component acts by a character, with regular character function `Θ`. Let `f` be a continuous
function on `⁰G`, `K`-finite on both sides, with every order-zero seminorm
`ν_s(f) = sup |f| Ξ⁻¹ (1 + σ)^s` finite. Then `f Θ` is integrable on `⁰G`, and there is a
finite orthonormal family `v` of `K`-finite vectors spanning a `K`-stable subspace such that
`∫ f Θ = Σ_i ∫ f(g) ⟪v_i, τ(g) v_i⟫ dg`, each integral on the right converging absolutely. -/
def TemperedCharacterTraceOrderZeroStatement : Prop :=
  R.IsInnerType →
  ∀ (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (τ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
    τ.IsIrreducible → IsTempered R τ μ →
    (∀ (a : R.splitComponent) (y : τ.Space), τ.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y) →
    IsRegularCharacterFunction τ χ μ Θ →
  ∀ f : R.zeroGroup → ℂ, Continuous f →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : R.maximalCompact × R.maximalCompact => fun g : R.zeroGroup =>
        f (Subgroup.inclusion R.maximalCompact_le_zeroGroup k.1 * g *
          Subgroup.inclusion R.maximalCompact_le_zeroGroup k.2))) →
    (∀ s : ℝ, 0 ≤ s →
      HarishChandraSchwartz.nu
        (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi dI (g : G))
        (fun g : R.zeroGroup => R.cartanLength (g : G)) s f < ⊤) →
    Integrable (fun g : R.zeroGroup => f g * Θ g) μ ∧
    ∃ (n : ℕ) (v : Fin n → τ.Space),
      Orthonormal ℂ v ∧
      (∀ (k : R.maximalCompact) (i : Fin n),
        τ.action (k : G) (v i) ∈ Submodule.span ℂ (Set.range v)) ∧
      (∀ i, v i ∈ kFiniteVectors (linearRepresentation τ.action) R.maximalCompact) ∧
      (∀ i, Integrable (fun g : R.zeroGroup => f g * ⟪v i, τ.action (g : G) (v i)⟫_ℂ) μ) ∧
      ∫ g, f g * Θ g ∂μ = ∑ i, ∫ g, f g * ⟪v i, τ.action (g : G) (v i)⟫_ℂ ∂μ

end Langlands.RealReductive
