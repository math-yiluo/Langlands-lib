import Langlands.Algebra.CentralSimpleReducedTrace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Matching invariant forms on split and division trace-zero factors -/

noncomputable section
open scoped TensorProduct
open Module
universe u
namespace Langlands.CentralSimple

/-- If a split invariant form and a division-side function agree after extending
scalars along an algebra identification fixing the center, they are transferred
from trace and reduced trace by the same functional. -/
def TraceZeroInnerComparisonStatement : Prop :=
  ∀ {K E V D L : Type u} [Field K] [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module K V] [IsScalarTower K E V]
    [DivisionRing D] [Algebra E D] [FiniteDimensional E D] [Algebra.IsCentral E D]
    [Algebra K D] [IsScalarTower K E D] [Field L] [Algebra K L],
    finrank E V = reducedDegree E D →
    ∀ (e : L ⊗[K] D ≃ₐ[L] L ⊗[K] End E V),
    (∀ a : E, e (1 ⊗ₜ[K] algebraMap E D a) = 1 ⊗ₜ[K] algebraMap E (End E V) a) →
    let S := LinearMap.ker (LinearMap.trace E V)
    let T := LinearMap.ker (reducedTraceLinear E D)
    ∀ (B : LinearMap.BilinForm K S) (q : T → K), B ≠ 0 → (∀ x y, B x y = B y x) →
      (∀ x y z a b : S, a.val = x.val * y.val - y.val * x.val →
        b.val = y.val * z.val - z.val * y.val → B a z = B x b) →
      (∀ x : T, ∃ z : L ⊗[K] S,
        (S.subtype.restrictScalars K).baseChange L z = e (1 ⊗ₜ[K] x.val) ∧
        algebraMap K L (q x) = B.baseChange L z z) →
      ∃ l : E →ₗ[K] K, Function.Surjective l ∧
        (∀ x y : S, B x y = l (LinearMap.trace E V (x.val * y.val))) ∧
        ∀ x : T, q x = l (reducedTraceLinear E D (x.val ^ 2))

end Langlands.CentralSimple
