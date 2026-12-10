import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.SphericalFunction

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **Conjugation integrals on the elliptic regular set** (derived: the sources, Harish-Chandra
1975, §17, Theorem 1, p. 145, and 1966, Theorem 5, p. 32, Lemmas 26 and 27, pp. 35–37, treat
Schwartz functions or connected groups; the Markdown sketches the transfer). Let `V` be
the set of elliptic regular elements of `⁰G`. (i) For some `r ≥ 0` the integrals
`∫ Ξ(x⁻¹ y x) (1 + σ(x⁻¹ y x))^{-r} dμ(x)` over `⁰G` converge for `y ∈ V` and are bounded on
compact subsets of `V`. (ii) For a continuous `f` on `⁰G` all of whose order-zero Schwartz
seminorms `ν_s(f) = sup |f| Ξ⁻¹ (1 + σ)^s` are finite, `y ↦ ∫ f(x⁻¹ y x) dμ(x)` is
continuous on `V`. -/
def EllipticOrbitalWeightStatement : Prop :=
  R.IsInnerType →
  ∀ (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  let V : Set R.zeroGroup := {y | R.IsEllipticRegular (y : G)}
  let w := fun (r : ℝ) (g : R.zeroGroup) =>
    RealReductiveGroup.sphericalXi dI (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)
  (∃ r : ℝ, 0 ≤ r ∧
    (∀ y ∈ V, Integrable (fun x => w r (x⁻¹ * y * x)) μ) ∧
    ∀ C ⊆ V, IsCompact C → ∃ M : ℝ, ∀ y ∈ C, (∫ x, w r (x⁻¹ * y * x) ∂μ) ≤ M) ∧
  ∀ f : R.zeroGroup → ℂ, Continuous f →
    (∀ s : ℝ, 0 ≤ s → HarishChandraSchwartz.nu
      (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi dI (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) s f < ⊤) →
    ContinuousOn (fun y => ∫ x, f (x⁻¹ * y * x) ∂μ) V

end Langlands.RealReductive
