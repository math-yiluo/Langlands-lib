import Langlands.GroupScheme.KottwitzTraceReductionStatement
import Mathlib.Algebra.Lie.TraceForm

/-! # Assembly of trace decompositions for commuting perfect factors -/

noncomputable section
universe u
namespace Langlands.GroupScheme
open KottwitzHilbert

/-- Trace decompositions on commuting perfect factors combine, together with a
common central summand, into a trace decomposition of the pulled-back Killing
forms with the sum of the individual indices. -/
def KottwitzKillingAssemblyStatement : Prop :=
  ∀ {K A C Z : Type u} [Field K] [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    [LieRing C] [LieAlgebra K C] [FiniteDimensional K C] [AddCommGroup Z] [Module K Z]
    {ι : Type u} [Fintype ι] {X Y : ι → Type u}
    [∀ t, AddCommGroup (X t)] [∀ t, Module K (X t)]
    [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]
    (a : Z →ₗ[K] A) (b : Z →ₗ[K] C) (i : ∀ t, X t →ₗ[K] A) (j : ∀ t, Y t →ₗ[K] C)
    (r : ι → ℕ),
    (∀ z, killingForm K A (a z) (a z) = killingForm K C (b z) (b z)) →
    (∀ t, TraceDecomposition (r t) (fun x => killingForm K A (i t x) (i t x))
      (fun y => killingForm K C (j t y) (j t y))) →
    (∀ t x, i t x ∈ Submodule.span K {⁅i t u, i t w⁆ | (u : X t) (w : X t)}) →
    (∀ t y, j t y ∈ Submodule.span K {⁅j t u, j t w⁆ | (u : Y t) (w : Y t)}) →
    (∀ t x z, ⁅i t x, a z⁆ = 0) → (∀ t y z, ⁅j t y, b z⁆ = 0) →
    (∀ t s, t ≠ s → ∀ x y, ⁅i t x, i s y⁆ = 0) →
    (∀ t s, t ≠ s → ∀ x y, ⁅j t x, j s y⁆ = 0) →
    TraceDecomposition (∑ t, r t)
      (fun p : Z × (∀ t, X t) => let x := a p.1 + ∑ t, i t (p.2 t); killingForm K A x x)
      (fun p : Z × (∀ t, Y t) => let y := b p.1 + ∑ t, j t (p.2 t); killingForm K C y y)

end Langlands.GroupScheme
