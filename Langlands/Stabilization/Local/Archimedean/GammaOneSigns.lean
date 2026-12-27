import Langlands.Stabilization.Local.Archimedean.GammaOne

/-! # Prescribing signs while avoiding exceptional hyperplanes in MW IX.5.15 -/

noncomputable section

namespace Langlands.Stabilization.Local.Archimedean

/-- Move each affine argument by an even integer, making its real part have the
sign prescribed by its last nonzero coordinate. Avoid a finite family of affine
hyperplanes whose linear parts are nonzero on the span of the directions. -/
def GammaOneSignsStatement : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}
    (A H : Finset ((V →L[ℂ] ℂ) × ℂ)) (E : Fin n → V)
    (r : (V →L[ℂ] ℂ) × ℂ → Fin n) (D : ℕ), 0 < D →
    (∀ a ∈ A, ∀ i, ∃ k : ℤ, (D : ℂ) * a.1 (E i) = k) →
    (∀ a ∈ A, a.1 (E (r a)) ≠ 0 ∧ ∀ i, r a < i → a.1 (E i) = 0) →
    (∀ h ∈ H, ∃ i, h.1 (E i) ≠ 0) →
    ∀ (z : V) (σ : Fin n → ℤ), (∀ i, σ i ≠ 0) →
      ∃ w : V, (∀ h ∈ H, h.1 w + h.2 ≠ 0) ∧
        ∀ a ∈ A, (∃ k : ℤ, a.1 w = a.1 z + 2 * k) ∧
          0 < (a.1 w + a.2).re * (σ (r a) * (a.1 (E (r a))).re)

end Langlands.Stabilization.Local.Archimedean
