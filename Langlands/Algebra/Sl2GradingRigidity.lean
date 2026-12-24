import Mathlib.LinearAlgebra.DFinsupp

/-! # Rigidity of integer gradings adapted to an `sl₂`-triple

An integer grading of a vector space `V` is adapted to endomorphisms `h, e, f` when `h` acts on
degree `n` by the scalar `n`, `e` raises degrees by two and `f` lowers them by two
(`Langlands.Algebra.IsSl2Grading`). The statement `Langlands.Algebra.Sl2GradingRigidityStatement`
asserts that such a grading supported in `[-M, M]` is determined by `h, e, f` once
`e f - f e = h` and the integers `1, …, M` are nonzero in the field. -/

universe u v

namespace Langlands.Algebra

section Grading

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- An integer grading `A` of `V`, supported in `[-M, M]`, on which `h` acts on degree `n` by the
scalar `n`, `e` raises the degree by two and `f` lowers it by two. The grading is internal: the
degrees `A n` span `V` and are independent. -/
structure IsSl2Grading (A : ℤ → Submodule K V) (h e f : Module.End K V) (M : ℕ) : Prop where
  total : iSup A = ⊤
  independent : iSupIndep A
  bounded : ∀ n : ℤ, (M : ℤ) < |n| → A n = ⊥
  cartan : ∀ (n : ℤ) (x : V), x ∈ A n → h x = (n : K) • x
  raise : ∀ (n : ℤ) (x : V), x ∈ A n → e x ∈ A (n + 2)
  lower : ∀ (n : ℤ) (x : V), x ∈ A n → f x ∈ A (n - 2)

end Grading

/-- **Rigidity of `sl₂`-adapted integer gradings.** Let `K` be a field, `V` a vector space over
`K` and `h, e, f` endomorphisms of `V` with `e f - f e = h`. Let `M` be a natural number such
that `1, …, M` are nonzero in `K`. Then any two integer gradings of `V` supported in `[-M, M]`
and adapted to `h, e, f` (`IsSl2Grading`) coincide. -/
def Sl2GradingRigidityStatement : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (A B : ℤ → Submodule K V) (h e f : Module.End K V) (M : ℕ),
    IsSl2Grading A h e f M → IsSl2Grading B h e f M →
    (∀ x, e (f x) - f (e x) = h x) →
    (∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0) →
    A = B

end Langlands.Algebra
