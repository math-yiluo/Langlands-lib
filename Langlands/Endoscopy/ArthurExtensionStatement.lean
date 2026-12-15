import Langlands.Endoscopy.WhittakerTwist

/-! # Normalization and quotient descent in Arthur's extension -/

noncomputable section
namespace Langlands.Endoscopy
open Whittaker

universe u v w z

/-- Normalize a given twisted equivalence on a module with scalar automorphisms.
The last clause includes independence of the nonzero functional on the line. -/
def WhittakerNormalizationStatement : Prop :=
  ∀ {G : Type u} [Group G] {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
    (θ : G ≃* G) (_ : Function.Involutive θ) (I : Representation k G V)
    (N : Subgroup G) (χ : N →* kˣ)
    (_ : ∀ n : N, ∃ m : N, θ n = m.val ∧ χ m = χ n)
    (Ω : functionals N χ I) (_ : Ω ≠ 0)
    (_ : ∀ ℓ : functionals N χ I, ∃ a : k, ℓ = a • Ω)
    (S : V ≃ₗ[k] V) (_ : ∀ g x, S (I g x) = I (θ g) (S x))
    (_ : ∀ A : V ≃ₗ[k] V, (∀ g x, A (I g x) = I g (A x)) →
      ∃ a : k, ∀ x, A x = a • x),
    ∃ T : WhittakerTwist θ I Ω, Function.Involutive T.op ∧
      ∀ (ℓ : functionals N χ I) (U : WhittakerTwist θ I ℓ), U.op = T.op

/-- Descend the normalized involution through a surjective quotient map spanning
its intertwining space. One operator works for every map in that space. -/
def ArthurQuotientStatement : Prop :=
  ∀ {G : Type u} [Group G] {k : Type v} [Field k]
    {V : Type w} [AddCommGroup V] [Module k V] {W : Type z} [AddCommGroup W] [Module k W]
    (θ : G ≃* G) (I : Representation k G V) (π : Representation k G W)
    {N : Subgroup G} {χ : N →* kˣ} {Ω : functionals N χ I}
    (T : WhittakerTwist θ I Ω) (_ : Function.Involutive T.op)
    (q : I.IntertwiningMap π) (_ : Function.Surjective q)
    (_ : ∀ r : I.IntertwiningMap π, ∃ a : k, ∀ x, r x = a • q x)
    (S : W ≃ₗ[k] W) (_ : ∀ g y, S (π g y) = π (θ g) (S y)),
    ∃! A : W ≃ₗ[k] W, Function.Involutive A ∧
      (∀ g y, A (π g y) = π (θ g) (A y)) ∧
      ∀ (r : I.IntertwiningMap π) x, A (r x) = r (T.op x)

end Langlands.Endoscopy
