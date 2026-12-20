import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Coefficient extraction for central translates of unipotent distributions -/

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

/-- A test can meet infinitely many possible translates as it varies. For fixed
`f`, the entire orbit under `A` meets only finitely many contributing translates.
Central operators of `A` distinguish each pair of translates by generalized eigenvalues
on their contributing functionals. Isolate a translate by an operator depending
on the test, then recover the coefficients using independence within each
translate. The test space `E` can itself be the admissible unstable subspace. -/
def CentralTranslateStatement (E : Type u) [AddCommGroup E] [Module ℂ E]
    (Z : Type v) (J : Type w) (A : Subalgebra ℂ (Module.End ℂ E))
    (D : Z → J → (E →ₗ[ℂ] ℂ)) (c : Z → J →₀ ℂ)
    (_hfinite : ∀ f : E, {z | ∃ T : A, ∃ j ∈ (c z).support, D z j (T.val f) ≠ 0}.Finite)
    (_hsep : ∀ z y : Z, z ≠ y →
      ∃ (T : A) (a b : ℂ) (m n : ℕ), (∀ U : A, Commute T U) ∧ a ≠ b ∧
        (∀ j ∈ (c z).support, ∀ f : E, D z j (((T.val - a • 1) ^ m) f) = 0) ∧
        (∀ j ∈ (c y).support, ∀ f : E, D y j (((T.val - b • 1) ^ n) f) = 0)) :
    Prop :=
  (∀ (z : Z) (f : E), ∃ T : A,
    (∀ j ∈ (c z).support, D z j (T.val f) = D z j f) ∧
    ∀ y : Z, y ≠ z → ∀ j ∈ (c y).support, D y j (T.val f) = 0) ∧
  ((∀ z, LinearIndependent ℂ (D z)) →
    (∀ f : E, (∑ᶠ z, Finsupp.linearCombination ℂ (D z) (c z) f) = 0) →
    c = 0)

end Langlands.Stabilization.Geometric
