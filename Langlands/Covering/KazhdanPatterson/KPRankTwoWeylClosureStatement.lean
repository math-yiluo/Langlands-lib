import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylDifferenceStatement

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace Langlands.KazhdanPatterson
open RankTwoMoments

/-- At almost every parameter, allow simultaneous approximation of the
unweighted diagonal at each finite set of sufficiently large radii. -/
def KPFiniteWeylApprox {I : Type} (z : I → ℝ → Pair) (s R₀ : ℝ)
    (P : ℝ → I → ℝ → ℂ) : Prop :=
  let E := fun (R t : ℝ) => Complex.exp (↑(2 * R * t) * Complex.I)
  ∀ S : Finset ℝ, (∀ R ∈ S, R₀ < R) → ∀ᵐ t ∂volume, ∀ i, ∀ ε : ℝ, 0 < ε →
    ∃ a b c d : ℂ,
      (c ≠ 0 ∨ d ≠ 0 → RankTwoMoments.trace (z i t) ^ 2 * det (z i t) ^ (-1 : ℤ) - 4 =
        (E s t - E (-s) t)^2) ∧
      ∀ R ∈ S, ‖P R i t - ((R : ℂ) * a + b + E R t * c - E (-R) t * d)‖ < ε

/-- Finite-radius approximation suffices for common coefficients in the
asymptotic expansion of every word, allowing exceptional sets to depend on
the finite set of radii. -/
def KPRankTwoWeylClosureStatement : Prop :=
  ∀ (W I : Type) (w : W) (v : I → ℝ → W → Pair) (s R₀ : ℝ) (m : ℂ)
    (P : ℝ → I → ℝ → ℂ) (F : ℝ → List (W × ℕ × ℤ) → ℂ),
    (∀ i p, UnitaryLine fun t => v i t p) →
    KPFiniteWeylApprox (fun i t => v i t w) s R₀ P →
    (∀ᶠ R in atTop, SeriesIntegrable volume (P R)) →
    (∀ l, Tendsto (fun R => lineSum (fun i t => word l (v i t) * P R i t) / m - F R l)
      atTop (𝓝 0)) → KPWeylLineExpansion w F

end Langlands.KazhdanPatterson
