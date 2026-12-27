import Langlands.Stabilization.Local.Archimedean.GammaOne

/-! # Isolating diagonal products of inverse linear forms in MW IX.5.15 -/

noncomputable section

open Classical

namespace Langlands.Stabilization.Local.Archimedean

/-- The two possible signs in the directional coefficient identity. -/
def gammaChoice (s : Bool) : ℂ := if s then 1 else -1

/-- Each form uses only its designated coordinate, and the product uses every coordinate. -/
def GammaDiagonal {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}
    (f : α → V →L[ℂ] ℂ) (E : Fin n → V) (r : α → Fin n) (b : Finset α) : Prop :=
  b.image r = Finset.univ ∧ ∀ a ∈ b, ∀ i, i ≠ r a → f a (E i) = 0

/-- If an inverse product identity holds for all signs of the last occupied coordinates,
it persists on diagonal products, with each denominator replaced by its diagonal entry.
This isolates the diagonal contribution in the argument after MW IX.5.15 (4). -/
def GammaOneDiagonalStatement : Prop :=
  ∀ {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}
    (A : Finset α) (B : Finset (Finset α)) (c : Finset α → ℂ) (w : α → ℂ)
    (f : α → V →L[ℂ] ℂ) (E : Fin n → V) (r : α → Fin n),
    (∀ b ∈ B, b ⊆ A ∧ b.card = n) →
    (∀ a ∈ A, f a (E (r a)) ≠ 0 ∧ ∀ i, r a < i → f a (E i) = 0) →
    (∀ (σ : Fin n → Bool) (μ : V), (∀ a ∈ A, f a μ ≠ 0) →
      ∑ b ∈ B, c b * ∏ a ∈ b, (w a * gammaChoice (σ (r a))) * (f a μ)⁻¹ = 0) →
    ∑ b ∈ B.filter (GammaDiagonal f E r),
      c b * ∏ a ∈ b, w a * (f a (E (r a)))⁻¹ = 0

end Langlands.Stabilization.Local.Archimedean
