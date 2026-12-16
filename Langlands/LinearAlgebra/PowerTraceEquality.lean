import Mathlib.LinearAlgebra.Trace

/-! # Recovering a finite sum of traces of powers from all sufficiently large exponents -/

namespace Langlands.LinearAlgebra

universe w u u' v v'

/-- Weighted sum of traces of powers of a finite family of linear automorphisms. -/
noncomputable def powerTraceSum {K : Type w} [Field K] {ι : Type u} [Fintype ι]
    {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (c : ι → K) (F : ∀ i, V i ≃ₗ[K] V i) (n : ℕ) : K :=
  ∑ i, c i * LinearMap.trace K (V i) ((F i).toLinearMap ^ n)

/-- Eventual equality determines all powers, including exponent zero. -/
def PowerTraceEqualityStatement : Prop :=
  ∀ (K : Type w) [Field K] (ι : Type u) [Fintype ι] (ι' : Type u') [Fintype ι']
    (V : ι → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)]
    (V' : ι' → Type v') [∀ i, AddCommGroup (V' i)] [∀ i, Module K (V' i)]
    [∀ i, FiniteDimensional K (V' i)]
    (c : ι → K) (c' : ι' → K) (F : ∀ i, V i ≃ₗ[K] V i) (F' : ∀ i, V' i ≃ₗ[K] V' i)
    (N : ℕ), (∀ n ≥ N, powerTraceSum c F n = powerTraceSum c' F' n) →
    ∀ n : ℕ, powerTraceSum c F n = powerTraceSum c' F' n

end Langlands.LinearAlgebra
