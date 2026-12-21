import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic

/-! # Cancellation in the two finite germ sums of Arthur III §3 -/

open Filter

set_option autoImplicit false

universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

/-- Reduction of the right hand side of (3.3) at a fixed test. The indices
`m` and `a` stand for the initial Levi and the ambient group. The rational
class at `m` may occupy only part of the stable fibre. -/
def OrdinaryGermCancellationStatement : Prop :=
  ∀ (X : Type u) (F : Filter X) (L : Type v) [Fintype L] (m a : L), m ≠ a →
  ∀ (R : L → Type w) [∀ l, Fintype (R l)] (rational : Finset (R m))
    (central : Prop) (ell : Set (R a))
    (g gE : ∀ l, R l → X → ℂ) (c cE : ∀ l, R l → ℂ),
    (∀ l, l ≠ a → ∀ r, gE l r =ᶠ[F] g l r) →
    (∀ r, r ∉ rational → g m r =ᶠ[F] 0) →
    (∀ l, l ≠ m → l ≠ a → ∀ r, cE l r = c l r) →
    (∀ r, cE a r = c a r) →
    (¬central → ∀ r, gE a r =ᶠ[F] g a r) →
    (central → ∀ r ∈ ell, gE a r =ᶠ[F] g a r) →
    (central → ∀ r ∉ ell, c a r = 0) →
    (fun x => ∑ l, ∑ r, (gE l r x * cE l r - g l r x * c l r)) =ᶠ[F]
      fun x => ∑ r ∈ rational, g m r x * (cE m r - c m r)

/-- Reduction of (3.5) plus (3.6) at a fixed test. `L` indexes proper
Levis including `m`. The top germ has its own extended index set `D`.
The conditions on `principal` separate stability from vanishing. -/
def StableGermCancellationStatement : Prop :=
  ∀ (X : Type u) (F : Filter X) (D : Type w) [Fintype D]
    (central maximal unstable : Prop) (ell stable : Set D)
    (h : D → X → ℂ) (t : D → ℂ)
    (L : Type v) [Fintype L] (m : L) (E : L → Type z) [∀ l, Fintype (E l)]
    (e₀ : E m) (principal : ∀ l, E l → Prop) (weight : ∀ l, E l → ℂ)
    (S : ∀ l, E l → Type w) [∀ l e, Fintype (S l e)]
    (k : ∀ l e, S l e → X → ℂ) (s : ∀ l e, S l e → ℂ),
    (maximal → unstable) →
    (¬central → ∀ d, ¬(maximal ∧ d ∈ stable) → h d =ᶠ[F] 0) →
    (central → ∀ d ∈ ell, ¬(maximal ∧ d ∈ stable) → h d =ᶠ[F] 0) →
    (central → ∀ d ∉ ell, t d = 0) →
    (unstable → ∀ d ∈ stable, t d = 0) →
    (∀ l, l ≠ m → ∀ e, principal l e → maximal) →
    (∀ l, l ≠ m → ∀ e, ¬principal l e → ∀ r, s l e r = 0) →
    (∀ l, l ≠ m → ∀ e, principal l e → unstable → ∀ r, s l e r = 0) →
    (∀ e : E m, e = e₀) → weight m e₀ = 1 →
    (fun x => (∑ d, h d x * t d) +
      ∑ l, ∑ e, ∑ r, weight l e * k l e r x * s l e r) =ᶠ[F]
      fun x => ∑ r, k m e₀ r x * s m e₀ r

/-- Both reductions use germ equalities, allowing a separate neighborhood
for each index before taking the finite sums. -/
def GermCancellationStatement : Prop :=
  OrdinaryGermCancellationStatement.{u,v,w} ∧ StableGermCancellationStatement.{u,v,w,z}

end Langlands.Stabilization.Ordinary.Local
