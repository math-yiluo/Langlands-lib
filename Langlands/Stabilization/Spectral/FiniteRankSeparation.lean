import Langlands.LinearAlgebra.FiniteRankTrace
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Finite-rank trace separation for simple modules -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

universe uA uM uI

/-- Trace on the whole module after applying `B` and then the action of `a`. -/
def translatedTrace {A : Type uA} [Ring A] [Algebra ℂ A]
    {M : Type uM} [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    (B : finiteRankEnd M) (a : A) : ℂ :=
  FiniteRankEnd.trace ⟨(DistribSMul.toLinearMap ℂ M a).comp B.val,
    B.property.comp_left (DistribSMul.toLinearMap ℂ M a)⟩

/-- Interpolation of translated finite-rank traces on pairwise inequivalent simple
modules. Only one nonzero action of finite rank per module is required.
The maps `B i` may include twists and need not belong to the acting algebra. -/
def FiniteRankSeparationStatement : Prop :=
  ∀ (A : Type uA) [Ring A] [Algebra ℂ A] (ι : Type uI) [Fintype ι]
    (M : ι → Type uM) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, Module A (M i)] [∀ i, IsScalarTower ℂ A (M i)] [∀ i, IsSimpleModule A (M i)],
    Pairwise (fun i j => ¬ Nonempty (M i ≃ₗ[A] M j)) →
    (∀ i, ∃ b : A, DistribSMul.toLinearMap ℂ (M i) b ≠ 0 ∧
      DistribSMul.toLinearMap ℂ (M i) b ∈ finiteRankEnd (M i)) →
    ∀ B : ∀ i, finiteRankEnd (M i), (∀ i, B i ≠ 0) →
    ∀ c : ι → ℂ, ∃ a : A, ∀ i, translatedTrace (B i) a = c i

end Langlands.Stabilization.Spectral
