import Langlands.Stabilization.Geometric.CentralTranslate

/-! # Coefficient extraction on admissible tests with locally bounded orders -/

set_option autoImplicit false

universe u v w t

namespace Langlands.Stabilization.Geometric

/-- A sum of distributions on central translates vanishes on a set of admissible
tests. On the orbit of each test under the multiplier algebra only finitely many
translates contribute, and each pair has distinct generalized eigenvalues for a
central multiplier. The exponents may depend on the test. First separate the
translates on the admissible set, then recover coefficients of any expansion
in functions independent on that set. -/
def AdmissibleTranslateStatement
    (E : Type u) [AddCommGroup E] [Module ℂ E] (X : Set E)
    (A : Type v) [Ring A] [Algebra ℂ A] (ρ : A →ₐ[ℂ] Module.End ℂ E)
    (Z : Type w) (D : Z → E →ₗ[ℂ] ℂ)
    (_hpres : ∀ f ∈ X, ∀ U : A, ρ U f ∈ X)
    (_hfinite : ∀ f ∈ X, {z | ∃ U : A, D z (ρ U f) ≠ 0}.Finite)
    (_hsep : ∀ f ∈ X, ∀ z y : Z, z ≠ y →
      ∃ (T : A) (a b : ℂ) (m n : ℕ), (∀ U : A, Commute T U) ∧ a ≠ b ∧
        (∀ U : A, D z (ρ ((T - a • 1) ^ m * U) f) = 0) ∧
        (∀ U : A, D y (ρ ((T - b • 1) ^ n * U) f) = 0))
    (_hzero : ∀ f ∈ X, (∑ᶠ z, D z f) = 0) : Prop :=
  (∀ z, ∀ f ∈ X, D z f = 0) ∧
  (∀ (z : Z) (J : Type t) (B : J → X → ℂ) (c : J →₀ ℂ),
    LinearIndependent ℂ B →
    (∀ f : X, D z f.val = Finsupp.linearCombination ℂ B c f) → c = 0)

end Langlands.Stabilization.Geometric
