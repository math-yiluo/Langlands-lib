import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Coefficients of an action under translation in the first factor -/

universe u v w z t r

namespace Langlands.Algebra

/-- In two successive exterior expansions, translation by a primitive family of
anticommuting generators induces the signed insertion rule on the coefficients
of a compatible action. The two evaluations model restriction to the identity. -/
def ExteriorTranslationStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (I : Type z) [LinearOrder I] [Fintype I] (b : Module.Basis I F V)
    (R : Type w) [Ring R] [Algebra F R] (S : Type t) [Ring S] [Algebra F S]
    (T : Type r) [Ring T] [Algebra F T]
    (p : ExteriorAlgebra F V →ₐ[F] S) (q ρ : R →ₐ[F] S)
    (P : ExteriorAlgebra F V →ₐ[F] T) (Q Δ θ : S →ₐ[F] T)
    (κ : S ≃ₗ[F] (Finset I → R)) (μ : T ≃ₗ[F] (Finset I → S))
    (e : S →+* R) (E : T →+* S),
    (∀ z, z = ∑ s, p (b.ExteriorAlgebra s) * q (κ z s)) →
    (∀ t, t = ∑ s, P (b.ExteriorAlgebra s) * Q (μ t s)) →
    (∀ i, e (p (ExteriorAlgebra.ι F (b i))) = 0) →
    (∀ i, E (P (ExteriorAlgebra.ι F (b i))) = 0) →
    (∀ x, e (q x) = x) → (∀ z, E (Q z) = z) →
    (∀ x, e (ρ x) = x) → (∀ z, E (Δ z) = z) →
    (∀ i j, Q (p (ExteriorAlgebra.ι F (b j))) * P (ExteriorAlgebra.ι F (b i)) =
      -(P (ExteriorAlgebra.ι F (b i)) * Q (p (ExteriorAlgebra.ι F (b j))))) →
    (∀ j, Δ (p (ExteriorAlgebra.ι F (b j))) = P (ExteriorAlgebra.ι F (b j)) +
      Q (p (ExteriorAlgebra.ι F (b j)))) →
    (∀ x, Δ (q x) = Q (q x)) → (∀ a, θ (p a) = P a) →
    (∀ x, θ (q x) = Q (ρ x)) → (∀ x, Δ (ρ x) = θ (ρ x)) →
    let A := fun (i : I) (x : R) => κ (ρ x) {i}
    (∀ x, κ (ρ x) ∅ = x) ∧ (∀ i j x, A i (A j x) + A j (A i x) = 0) ∧
    ∀ (i : I) (s : Finset I), i ∉ s → ∃ u : ℤˣ,
      ∀ x, κ (ρ (A i x)) s = u • κ (ρ x) (insert i s)

end Langlands.Algebra
