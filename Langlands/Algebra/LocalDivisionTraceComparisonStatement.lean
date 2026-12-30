import Langlands.Algebra.CentralSimpleReducedTrace
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Trace.Basic

/-! # Comparing the trace forms of a local division algebra and a split algebra -/

noncomputable section
universe u
namespace Langlands.CentralDivision

/-- In odd degree the trace forms match. In even degree they match after adjoining
one transferred quadratic norm on the division side and its non-norm multiple on
the split side. The linear traces match in both cases. -/
def LocalDivisionTraceComparisonStatement : Prop :=
  ∀ (K D : Type u) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] [Algebra.IsCentral K D],
    let d := CentralSimple.reducedDegree K D
    let T := CentralSimple.reducedTraceLinear K D
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
      IsGalois K L ∧ Module.finrank K L = d ∧
      (¬ Even d → ∃ e : D ≃ₗ[K] Module.End K L, ∀ x : D,
        T x = LinearMap.trace K L (e x) ∧ T (x ^ 2) = LinearMap.trace K L (e x ^ 2)) ∧
      (Even d → ∃ (τ : L ≃ₐ[K] L) (c : Kˣ), τ ≠ 1 ∧ τ ^ 2 = 1 ∧
        (¬ ∃ y : L, y * τ y = algebraMap K L (c : K)) ∧
        ∃ e : (D × L) ≃ₗ[K] (Module.End K L × L), ∀ p : D × L,
          T p.1 = LinearMap.trace K L (e p).1 ∧
          T (p.1 ^ 2) + Algebra.trace K L (p.2 * τ p.2) =
            LinearMap.trace K L ((e p).1 ^ 2) +
              (c : K) * Algebra.trace K L ((e p).2 * τ (e p).2))

end Langlands.CentralDivision
