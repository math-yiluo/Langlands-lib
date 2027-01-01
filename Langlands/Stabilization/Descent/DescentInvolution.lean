import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! # Pairing restrictions for involutions of simply laced factors -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

universe u v w

/-- Fixed roots and pairing parity under a based involution. The three
conditions on the simple orbits are used for the even path, odd path
and fork respectively. -/
def DescentInvolutionStatement : Prop :=
  ∀ {I : Type u} [Finite I] {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum I M N) [P.IsReduced] (B : P.Base) (σ : Equiv.Perm I),
    (∀ i j : B.support, P.pairing i.val j.val = P.pairing j.val i.val) →
    Function.Involutive σ → (∀ i, σ i ∈ B.support ↔ i ∈ B.support) →
    (∀ i j, P.pairing (σ i) (σ j) = P.pairing i j) →
    (∀ x y, P.pairing x y = P.pairing y x) ∧
    ((∀ i ∈ B.support, σ i ≠ i) →
      ∀ x, σ x = x → ∃ y, P.root x = P.root y + P.root (σ y)) ∧
    ((∀ i j, i ∈ B.support → j ∈ B.support → σ i = i → σ j = j → i = j) →
      ∀ x y, σ x = x → σ y = y → Even (P.pairing x y)) ∧
    ((∀ i ∈ B.support, σ i ≠ i → P.pairing i (σ i) = 0) →
      (∀ x, σ x ≠ x → P.pairing x (σ x) = 0) ∧
      ((∀ i j, i ∈ B.support → j ∈ B.support → σ i ≠ i → σ j ≠ j → i = j ∨ σ i = j) →
        ∀ x y, Even (P.pairing x y + P.pairing x (σ y))))

end Langlands.Stabilization.Descent
