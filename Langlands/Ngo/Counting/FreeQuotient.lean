import Langlands.Ngo.Counting.TwistedPoint

/-! # Twisted points after taking a free quotient

The point and group maps can be the projections modulo a Frobenius-stable
lattice. Only freeness and the descriptions of the fibres enter here.
-/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v u' v' w

/-- Taking the quotient by a freely acting kernel preserves the twisted
groupoid and the mass for characters pulled back from the quotient. -/
def FreeQuotientStatement : Prop :=
  ∀ (P : Type u) [Group P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
    (Q : Type u') [Group Q] (N : Type v') [MulAction Q N]
    (σ' : Q ≃* Q) (τ' : N ≃ N) (he' : ∀ h n, τ' (h • n) = σ' h • τ' n)
    (q : P →* Q) (π : M → N),
    Function.Surjective q → Function.Surjective π →
    (∀ h, q (σ h) = σ' (q h)) → (∀ m, π (τ m) = τ' (π m)) →
    (∀ h m, π (h • m) = q h • π m) →
    (∀ m m', π m = π m' → ∃! h : P, q h = 1 ∧ h • m = m') →
    ∃ e : TwistedGroupoid σ τ he ≌ TwistedGroupoid σ' τ' he',
      (∀ x, (e.functor.obj x).back.point = π x.back.point ∧
        (e.functor.obj x).back.twist = q x.back.twist) ∧
      (∀ x y (f : x ⟶ y), (e.functor.map f).hom = q f.hom) ∧
      ∀ H' : IsFinite (TwistedGroupoid σ' τ' he'),
        ∃ H : IsFinite (TwistedGroupoid σ τ he),
          ∀ (K : Type w) [Field K] [CharZero K] (χ : Q →* Kˣ) (hχ : ∀ a, χ (σ' a) = χ a),
            ∃ h : ∀ p, (χ.comp q) (σ p) = (χ.comp q) p,
              weightedCard H (twistWeight σ τ he (χ.comp q) h) =
              weightedCard H' (twistWeight σ' τ' he' χ hχ)

end Langlands.Ngo.Counting
