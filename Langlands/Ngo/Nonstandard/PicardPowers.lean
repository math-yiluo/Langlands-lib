import Langlands.Ngo.Nonstandard.StableMass
import Langlands.LinearAlgebra.PowerTraceEqualityProof

/-! # Stable Picard counts in positive extension degrees -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.Nonstandard

open Counting Langlands.LinearAlgebra

universe u v t w x y

variable {P : Type u} [CommGroup P] {M : Type v} [MulAction P M]
  (σ : MulAut P) (τ : Equiv.Perm M) (he : ∀ g m, τ (g • m) = σ g • τ m)

include he in
theorem picardPow_smul (n : ℕ) (g : P) (m : M) :
    (τ ^ n) (g • m) = (σ ^ n) g • (τ ^ n) m := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, he, MulAut.mul_apply,
      Equiv.Perm.mul_apply]

/-- A component map with finite fixed kernel and finite twisted quotient in each
positive degree. The Frobenius maps and the action are shared by all degrees. -/
structure PicardPowers where
  C : Type t
  [groupC : Group C]
  q : P →* C
  fixed : ∀ n : ℕ, 0 < n → Finite (FixedKernel q (σ ^ n))
  finite : ∀ n : ℕ, 0 < n → GroupoidCardinality.IsFinite
    (TwistedGroupoid (σ ^ n) (τ ^ n) (picardPow_smul σ τ he n))

namespace PicardPowers

attribute [local instance] groupC

variable {σ τ he} (D : PicardPowers σ τ he)

/-- The unweighted stable count multiplied by the fixed kernel cardinality. -/
def mass (n : ℕ) (hn : 0 < n) : ℂ :=
  (Nat.card (FixedKernel D.q (σ ^ n)) : ℂ) * stableCard (D.finite n hn)

theorem fixed_one : Finite (FixedKernel D.q σ) := by
  simpa only [pow_one] using D.fixed 1 Nat.one_pos

theorem mass_one (hf : GroupoidCardinality.IsFinite (TwistedGroupoid σ τ he)) :
    D.mass 1 Nat.one_pos = (Nat.card (FixedKernel D.q σ) : ℂ) * stableCard hf := by
  have h (a : MulAut P) (b : Equiv.Perm M) (hab : ∀ g m, b (g • m) = a g • b m)
      (fin : GroupoidCardinality.IsFinite (TwistedGroupoid a b hab))
      (ha : a = σ) (hb : b = τ) : stableCard fin = stableCard hf := by
    subst a b
    rfl
  unfold mass
  rw [h _ _ _ (D.finite 1 Nat.one_pos) (pow_one _) (pow_one _), pow_one]

variable {K : Type w} [Field K] (e : K →+* ℂ)

/-- A single finite family of weighted Frobenius traces computing the products
in all positive degrees, after applying a field embedding. -/
def HasTraces : Prop :=
  ∃ (ι : Type x) (_ : Fintype ι) (V : ι → Type y) (_ : ∀ i, AddCommGroup (V i))
    (_ : ∀ i, Module K (V i)) (_ : ∀ i, FiniteDimensional K (V i))
    (c : ι → K) (F : ∀ i, V i ≃ₗ[K] V i),
    ∀ n (hn : 0 < n), D.mass n hn = e (powerTraceSum c F n)

variable {P' : Type*} [CommGroup P'] {M' : Type*} [MulAction P' M']
  {σ' : MulAut P'} {τ' : Equiv.Perm M'} {he' : ∀ g m, τ' (g • m) = σ' g • τ' m}
  (E : PicardPowers σ' τ' he')

/-- Equality over all sufficiently large degrees implies equality at every
positive degree when both sides have trace formulas over the same field. -/
theorem mass_eq_of_tail (hd : D.HasTraces e) (he' : E.HasTraces e) (N : ℕ)
    (ht : ∀ n (hn : 0 < n), N ≤ n → D.mass n hn = E.mass n hn) (r : ℕ) (hr : 0 < r) :
    D.mass r hr = E.mass r hr := by
  obtain ⟨ι, _, V, _, _, _, c, F, hF⟩ := hd
  obtain ⟨ι', _, V', _, _, _, c', F', hF'⟩ := he'
  rw [hF, hF']
  apply congrArg e
  refine powerTraceEquality K ι ι' V V' c c' F F' (N + 1) ?_ r
  intro n hn
  have hp : 0 < n := lt_of_le_of_lt (Nat.zero_le N) hn
  apply e.injective
  rw [← hF n hp, ← hF' n hp]
  exact ht n hp (Nat.le_of_succ_le hn)

end PicardPowers
end Langlands.Ngo.Nonstandard
