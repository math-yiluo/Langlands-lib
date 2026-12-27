import Langlands.Stabilization.Local.Archimedean.GammaOneLeading

/-! # Separation of finite expansions in shifted Γ₁ products, MW IX.5.15 -/

noncomputable section

open Classical

namespace Langlands.Stabilization.Local.Archimedean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The coordinate hypotheses in the separation argument. On the quotient by
the common central directions, the linear parts in `b` give a coordinate system.
`E` lifts the dual basis, and `D` clears all the denominators of (6). -/
def GammaCoordinates (A H b : GammaMonomial V) (n : ℕ) : Prop :=
  ∃ (p : Fin n → (V →L[ℂ] ℂ) × ℂ) (E : Fin n → V) (D : ℕ),
    Finset.univ.image p = b ∧ (∀ i j, (p i).1 (E j) = if i = j then 1 else 0) ∧
    (∀ a ∈ A, ∀ v, a.1 v = ∑ i, a.1 (E i) * (p i).1 v) ∧
    0 < D ∧ (∀ a ∈ A, ∀ i, ∃ k : ℤ, (D : ℂ) * a.1 (E i) = k) ∧
    (∀ h ∈ H, ∃ i, h.1 (E i) ≠ 0)

/-- MW IX.5.15 for finite expansions after orienting all the linear forms
positively and collecting terms up to permutations. `H` lists the affine
equations of the excluded hyperplanes. -/
def GammaOneSeparationStatement : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {J : Type*} [Fintype J]
    (B : J → Finset (GammaMonomial V)) (c : J → GammaMonomial V → ℂ)
    (j₀ : J) (A H : GammaMonomial V) (v : V) (n : ℕ),
    0 < n → (∀ j, ∀ b ∈ B j, b ⊆ A ∧ b.card = n) →
    (∀ a ∈ A, 0 < (a.1 v).re ∧ a.2.re = 0) →
    (∀ b ∈ B j₀, GammaCoordinates A H b n) →
    (∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → GammaOneSelectorAt B c j₀ z) →
    (∀ b ∈ B j₀, c j₀ b = 0) ∧
      ∀ z, ∑ b ∈ B j₀, c j₀ b * gammaOneProduct b z = 0

end Langlands.Stabilization.Local.Archimedean
