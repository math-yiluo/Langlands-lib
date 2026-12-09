import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace

/-! # Isolated traces on generalized eigenspaces -/

open scoped BigOperators

namespace Langlands.LinearAlgebra

universe u v w

/-- **Weighted isolated traces.** Let `R` be an algebraically closed field, `V i` a finite family
of finite-dimensional `R`-spaces with weights `ε i`, and `T i`, `Ψ i` commuting endomorphisms of
`V i`. If `∑ i, ε i * tr (T i ^ m * Ψ i) = 0` for every `m ≥ 1`, then for every `μ ≠ 0` the
weighted sum of the traces of `Ψ i` on the generalized `μ`-eigenspaces of the `T i` is zero. -/
def WeightedIsolatedTraceStatement : Prop :=
  ∀ (R : Type u) [Field R] [IsAlgClosed R] (I : Type w) [Fintype I] (ε : I → R)
    (V : I → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)),
    (∀ m : ℕ, 0 < m → ∑ i, ε i * LinearMap.trace R (V i) (T i ^ m * Ψ i) = 0) →
    ∀ μ : R, μ ≠ 0 →
      ∑ i, ε i * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = 0

/-- **The graded isolated-trace lemma.** Let `V i`, `i < d`, be finite-dimensional spaces over
an algebraically closed field with commuting endomorphisms `T i`, `Ψ i`. If the alternating
trace of `T ^ m * Ψ` is the exponential sum `∑ μ ∈ Λ, a μ * μ ^ m` for every `m ≥ 1`, with
`Λ` a finite set of nonzero scalars, then the alternating trace of `Ψ` on the generalized
`μ`-eigenspaces of `T` is `a μ` for `μ ∈ Λ` and `0` for every other `μ ≠ 0`. -/
def GradedIsolatedTraceStatement : Prop :=
  ∀ (R : Type u) [Field R] [IsAlgClosed R] (d : ℕ)
    (V : Fin d → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)) (Λ : Finset R) (a : R → R),
    (∀ μ ∈ Λ, μ ≠ 0) →
    (∀ m : ℕ, 0 < m →
      ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R (V i) (T i ^ m * Ψ i) =
        ∑ μ ∈ Λ, a μ * μ ^ m) →
    ∀ μ : R, μ ≠ 0 →
      (μ ∈ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = a μ) ∧
      (μ ∉ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = 0)

/-- **The graded isolated-trace lemma from finitely many powers.** The conclusion of
`GradedIsolatedTraceStatement` under the hypothesis for the exponents `m` with
`D < m ≤ 2 D + |Λ|` only, `D` the sum of the dimensions of the `V i`. For `m > D` the
nilpotent part of `T i` on its generalized eigenspace for `0` does not contribute, the
difference of the two sides is a solution of a linear recurrence of order at most `D + |Λ|`
with nonzero constant coefficient, and it vanishes at `D + |Λ|` consecutive exponents. -/
def BoundedGradedIsolatedTraceStatement : Prop :=
  ∀ (R : Type u) [Field R] [IsAlgClosed R] (d : ℕ)
    (V : Fin d → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)) (Λ : Finset R) (a : R → R),
    (∀ μ ∈ Λ, μ ≠ 0) →
    (∀ m : ℕ, (∑ i : Fin d, Module.finrank R (V i)) < m →
      m ≤ 2 * (∑ i : Fin d, Module.finrank R (V i)) + Λ.card →
      ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R (V i) (T i ^ m * Ψ i) =
        ∑ μ ∈ Λ, a μ * μ ^ m) →
    ∀ μ : R, μ ≠ 0 →
      (μ ∈ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = a μ) ∧
      (μ ∉ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = 0)

/-- Weighted isolated traces over an arbitrary field. -/
def WeightedIsolatedTraceOverFieldStatement : Prop :=
  ∀ (R : Type u) [Field R] (I : Type w) [Fintype I] (ε : I → R)
    (V : I → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)),
    (∀ m : ℕ, 0 < m → ∑ i, ε i * LinearMap.trace R (V i) (T i ^ m * Ψ i) = 0) →
    ∀ μ : R, μ ≠ 0 →
      ∑ i, ε i * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = 0

/-- Graded isolated traces over an arbitrary field. -/
def GradedIsolatedTraceOverFieldStatement : Prop :=
  ∀ (R : Type u) [Field R] (d : ℕ)
    (V : Fin d → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)) (Λ : Finset R) (a : R → R),
    (∀ μ ∈ Λ, μ ≠ 0) →
    (∀ m : ℕ, 0 < m →
      ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R (V i) (T i ^ m * Ψ i) =
        ∑ μ ∈ Λ, a μ * μ ^ m) →
    ∀ μ : R, μ ≠ 0 →
      (μ ∈ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = a μ) ∧
      (μ ∉ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = 0)

/-- Graded isolated traces from finitely many powers over an arbitrary field. -/
def BoundedGradedIsolatedTraceOverFieldStatement : Prop :=
  ∀ (R : Type u) [Field R] (d : ℕ)
    (V : Fin d → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)) (Λ : Finset R) (a : R → R),
    (∀ μ ∈ Λ, μ ≠ 0) →
    (∀ m : ℕ, (∑ i : Fin d, Module.finrank R (V i)) < m →
      m ≤ 2 * (∑ i : Fin d, Module.finrank R (V i)) + Λ.card →
      ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R (V i) (T i ^ m * Ψ i) =
        ∑ μ ∈ Λ, a μ * μ ^ m) →
    ∀ μ : R, μ ≠ 0 →
      (μ ∈ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = a μ) ∧
      (μ ∉ Λ → ∑ i : Fin d, (-1 : R) ^ i.val * LinearMap.trace R ((T i).maxGenEigenspace μ)
        ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) = 0)

end Langlands.LinearAlgebra
