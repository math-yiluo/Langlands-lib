import Langlands.RingTheory.TwistedHattoriStallingsTrace

/-!
# Statement: vanishing of a null-homotopic alternating sum of twisted traces

Let `P_0, …, P_N` be finitely generated projective left `B`-modules with `θ`-semilinear
endomorphisms `t_i`, and `B`-linear maps `∂_i : P_{i+1} → P_i`, `s_i : P_i → P_{i+1}`
(`0 ≤ i < N`) with `s_i ∘ t_i = t_{i+1} ∘ s_i`, such that `∂ s + s ∂ = z • id` on every `P_i`
for a central `z ∈ B` (with the terms that do not exist omitted at the ends). Then
`z · Σ_i (-1)^i tr_θ(t_i) = 0` in `B_θ`. Neither exactness nor `∂ ∘ ∂ = 0` is assumed. The
file states this and does not prove it.
-/

namespace Langlands

universe u v

/-- Null-homotopic alternating sum. The modules are indexed by `ℕ` and only `P_0, …, P_N`
enter: `t i` is a `θ`-semilinear endomorphism of `P i`, `d i : P (i+1) → P i` and
`s i : P i → P (i+1)` are `B`-linear, and `z` is central in `B`. Hypotheses:

* `s_i (t_i x) = t_{i+1} (s_i x)` for `i < N`;
* on `P_0`: `∂_0 (s_0 x) = z • x` if `N > 0`, and `0 = z • x` if `N = 0`;
* on `P_{i+1}` for `i + 1 ≤ N`: `∂_{i+1} (s_{i+1} x) + s_i (∂_i x) = z • x`, the first term
  omitted when `i + 1 = N`.

Conclusion: `z · Σ_{i=0}^{N} (-1)^i tr_θ(t_i) = 0`, with `z ·` the map
`TwistedCocentre.centralMul`. -/
def TwistedTraceNullHomotopicStatement : Prop :=
  ∀ (B : Type u) [Ring B] (θ : B →+* B) (N : ℕ) (P : ℕ → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module B (P i)] [∀ i, Module.Finite B (P i)]
    [∀ i, Module.Projective B (P i)]
    (t : ∀ i, P i →ₛₗ[θ] P i) (d : ∀ i, P (i + 1) →ₗ[B] P i) (s : ∀ i, P i →ₗ[B] P (i + 1))
    (z : B) (hz : ∀ b : B, b * z = z * b),
    (∀ i, i < N → ∀ x : P i, s i (t i x) = t (i + 1) (s i x)) →
    (∀ x : P 0, (if 0 < N then d 0 (s 0 x) else 0) = z • x) →
    (∀ i, i + 1 ≤ N → ∀ x : P (i + 1),
      (if i + 1 < N then d (i + 1) (s (i + 1) x) else 0) + s i (d i x) = z • x) →
    TwistedCocentre.centralMul θ z hz
      (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i • twistedTrace (t i)) = 0

end Langlands
