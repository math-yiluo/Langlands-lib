import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open RankTwoMoments

/-- Mixed words with a continuous line contribution give vanishing discrete
Hecke moments at a prescribed system of traces and determinants. -/
def KPDiscreteLineMomentStatement : Prop :=
  ∀ (W I J : Type) (_w₀ : W) (z : I ⊕ J → W → Pair) (y : W → Pair) (R : W → ℝ),
    (∀ k w, Hermitian (z k w) ∧ ‖RankTwoMoments.trace (z k w)‖ ≤ R w) →
    (∀ w, Hermitian (y w)) →
    (∀ i w, RankTwoMoments.trace (z (.inl i) w) = RankTwoMoments.trace (y w) ∧
      det (z (.inl i) w) = det (y w)) →
    (∀ j, ∃ w, ¬ (RankTwoMoments.trace (z (.inr j) w) = RankTwoMoments.trace (y w) ∧
      det (z (.inr j) w) = det (y w))) →
    ∀ (a : I → ℂ) (b : J → ℂ) (t : List (W × ℕ × ℤ) → ℂ), LineTrace t →
      (∀ l, HasSum (fun k => word l (z k) * Sum.elim a b k) (t l)) →
      KPDiscreteHeckeMoment W a

end Langlands.KazhdanPatterson
