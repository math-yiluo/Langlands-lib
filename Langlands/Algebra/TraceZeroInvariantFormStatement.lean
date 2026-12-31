import Mathlib.LinearAlgebra.Trace

/-! # Invariant bilinear forms on the trace-zero endomorphisms -/

noncomputable section
universe u
namespace Langlands.CentralSimple

/-- A nonzero symmetric invariant form on the trace-zero endomorphisms, after
restriction of scalars, is a surjective transfer of the trace pairing. -/
def TraceZeroInvariantFormStatement : Prop :=
  ∀ {K E V : Type u} [Field K] [Field E] [CharZero E] [Algebra K E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module K V] [IsScalarTower K E V],
    let S := LinearMap.ker (LinearMap.trace E V)
    ∀ (B : S →ₗ[K] S →ₗ[K] K), B ≠ 0 → (∀ x y, B x y = B y x) →
      (∀ x y z a b : S, a.val = x.val * y.val - y.val * x.val →
        b.val = y.val * z.val - z.val * y.val → B a z = B x b) →
      ∃ l : E →ₗ[K] K, Function.Surjective l ∧ ∀ x y : S,
        B x y = l (LinearMap.trace E V (x.val * y.val))

end Langlands.CentralSimple
