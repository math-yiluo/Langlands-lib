import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Support

/-! # Smooth compactly supported tests and distributions on real manifolds -/

noncomputable section

open Function Set
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Analysis

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type uM) [TopologicalSpace M] [ChartedSpace H M]

/-- The submodule of complex-valued smooth functions with compact support. -/
def manifoldTestFunctions : Submodule ℂ (M → ℂ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨ContMDiff.add hf.1 hg.1, hf.2.add hg.2⟩
  smul_mem' c _f hf :=
    ⟨((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf.1,
      HasCompactSupport.smul_left (f := fun _ : M => c) hf.2⟩

/-- The space `C_c^∞(M, ℂ)` of smooth compactly supported tests on the whole manifold. -/
abbrev ManifoldTestFunction := ↥(manifoldTestFunctions I M)

namespace ManifoldTestFunction

variable {I M}

protected theorem contMDiff (f : ManifoldTestFunction I M) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (f : M → ℂ) := f.property.1

protected theorem hasCompactSupport (f : ManifoldTestFunction I M) :
    HasCompactSupport (f : M → ℂ) := f.property.2

variable (I) in
/-- The uniform norm on `L` of the order `j` derivative in the chart at `x`.
Here `L` is used inside the target of that chart. -/
def chartDerivativeSup (x : M) (L : Set E) (j : ℕ) (f : ManifoldTestFunction I M) : ℝ :=
  let e := extChartAt I x
  sSup ((fun y => ‖iteratedFDerivWithin ℝ j ((f : M → ℂ) ∘ e.symm) e.target y‖) '' L)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsManifold I ∞ M]

/-- Distribution continuity in its local form. On each fixed compact support inside a chart,
the functional is bounded by the sum of finitely many uniform coordinate derivative norms. -/
def IsDistribution (D : ManifoldTestFunction I M →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : M) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f : ManifoldTestFunction I M, tsupport (f : M → ℂ) ⊆ (extChartAt I x).symm '' L →
        ‖D f‖ ≤ C * ∑ j ∈ Finset.range (N + 1), chartDerivativeSup I x L j f

end ManifoldTestFunction

end Langlands.Analysis
