import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Support

/-! # A trace-zero obstruction to admissibility on the real special linear group -/

open scoped MatrixGroups
open Matrix Polynomial

namespace Langlands.Stabilization.Geometric

/-- Every nonzero right-`SO(2)`-finite function has a trace-zero point in its
topological support. At that point the adjoint action on traceless matrices
has shifted characteristic polynomial `X * (X + 2)^2`. -/
def SL2TraceZeroStatement : Prop :=
  ∀ f : SL(2, ℝ) → ℂ, f ≠ 0 →
    (∃ W : Submodule ℂ (SL(2, ℝ) → ℂ), W.FG ∧
      ∀ k : SL(2, ℝ), k.val.transpose * k.val = 1 → (fun x => f (x * k)) ∈ W) →
    ∃ x ∈ tsupport f, x.val.trace = 0 ∧
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        let H := fun v : Fin 3 → ℝ => !![v 0, v 1; v 2, -v 0]
        (∀ v, x.val * H v * x.val.adjugate = H (A *ᵥ v)) ∧
          (A - 1).charpoly = X * (X + 2) ^ 2

end Langlands.Stabilization.Geometric
