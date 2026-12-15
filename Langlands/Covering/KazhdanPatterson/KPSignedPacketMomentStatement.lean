import Langlands.Covering.KazhdanPatterson.KPDiscreteLineMomentStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open RankTwoMoments

/-- A discrete expansion for a fixed test. Only systems with nonzero weight
need to satisfy the spectral bounds. -/
def KPDiscreteWordSum {W I : Type} (z : I → W → Pair) (a : I → ℂ)
    (t : List (W × ℕ × ℤ) → ℂ) : Prop :=
  (∃ R : W → ℝ, ∀ i, a i ≠ 0 → ∀ w,
    Hermitian (z i w) ∧ ‖RankTwoMoments.trace (z i w)‖ ≤ R w) ∧
  ∀ l, HasSum (fun i => word l (z i) * a i) (t l)

/-- On the support of the weights, the chosen indices are exactly those with
the specified outside traces and determinants. -/
def KPDiscreteWordFibre {W I A : Type} (z : I → W → Pair) (a : I → ℂ)
    (y : W → Pair) (i : A → I) : Prop :=
  Function.Injective i ∧ ∀ k, a k ≠ 0 → (k ∈ Set.range i ↔
    ∀ w, RankTwoMoments.trace (z k w) = RankTwoMoments.trace (y w) ∧ det (z k w) = det (y w))

/-- Two discrete expansions differing by continuous lines give signed spherical
moments on their common fibre, allowing fixed indices of zero weight. -/
def KPSignedPacketMomentStatement : Prop :=
  ∀ (W I J A L : Type) (_w₀ : W) (y : W → Pair), (∀ w, Hermitian (y w)) →
    ∀ (z : I → W → Pair) (x : J → W → Pair) (a : I → ℂ) (b : J → ℂ)
      (t u : List (W × ℕ × ℤ) → ℂ),
    KPDiscreteWordSum z a t → KPDiscreteWordSum x b u → LineTrace (fun l => t l - u l) →
    ∀ (i : A → I) (j : L → J), KPDiscreteWordFibre z a y i → KPDiscreteWordFibre x b y j →
    ∀ p : A ⊕ L → ℂ, (∀ k, p (.inl k) = a (i k)) → (∀ k, p (.inr k) = -b (j k)) →
      KPDiscreteHeckeMoment W p

end Langlands.KazhdanPatterson
