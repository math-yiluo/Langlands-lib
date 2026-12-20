import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Grading and evaluation of unique coefficient expansions -/

universe u v w z t

namespace Langlands.Algebra

/-- In a unique expansion in homogeneous elements, each right coefficient
has the complementary degree. An evaluation that kills nonzero degrees
in the coefficient ring retains only terms of the matching weight. -/
def GradedExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] (R : Type v) [Ring R] [Algebra F R]
    (S : Type w) [Ring S] [Algebra F S]
    (H : ℤ → Submodule F R) [GradedAlgebra H]
    (J : ℤ → Submodule F S) [GradedAlgebra J]
    (I : Type z) [Fintype I] (w : I → ℤ) (c : I → S) (p : R →+* S),
    (∀ i, c i ∈ J (w i)) → (∀ n x, x ∈ H n → p x ∈ J n) →
    Function.Injective (fun f : I → R => ∑ i, c i * p (f i)) →
    ∀ (d : ℤ) (x : S) (f : I → R), x ∈ J d → x = ∑ i, c i * p (f i) →
      (∀ i, f i ∈ H (d - w i)) ∧
      ∀ (A : Type t) [Ring A] (e : S →+* A),
        (∀ n, n ≠ 0 → ∀ y ∈ H n, e (p y) = 0) →
        ∀ i, w i = d → (∀ j, w j = d → j = i) → e x = e (c i) * e (p (f i))

end Langlands.Algebra
