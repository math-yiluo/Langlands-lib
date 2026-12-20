import Langlands.Endoscopy.ArthurGamma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Specialization of opposite intertwining families on a complex line -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryGerm
open Filter Topology LocalFactor

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  {W : Type v} [AddCommGroup W] [Module ℂ W]

/-- The image of each fixed vector stays in a finite-dimensional space near zero,
with meromorphic coefficients. No condition is imposed on the value at zero. -/
def MeromorphicFamily (R : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∀ x, (∃ U : Submodule ℂ W, FiniteDimensional ℂ U ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), R z x ∈ U) ∧
    ∀ l : Module.Dual ℂ W, MeromorphicAt (fun z => l (R z x)) 0

/-- The operator obtained by analytic extension of all coefficients. -/
def Value (R : ℂ → V →ₗ[ℂ] W) (r : V →ₗ[ℂ] W) : Prop :=
  ∀ x (l : Module.Dual ℂ W), ExtendsAtZero (fun z => l (R z x)) (l (r x))

/-- The value assigned to a coefficient must agree with its punctured limit
whenever this limit exists. A pole is allowed. -/
def Continued (R : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∀ x (l : Module.Dual ℂ W), MeromorphicAt (fun z => l (R z x)) 0 ∧
    ∀ c, Tendsto (fun z => l (R z x)) (𝓝[≠] (0 : ℂ)) (𝓝 c) → l (R 0 x) = c

/-- Finite-dimensionality separately on each orbit, now including zero. -/
def LocallyFinite (R : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∀ x, ∃ U : Submodule ℂ W, FiniteDimensional ℂ U ∧ ∀ᶠ z in 𝓝 (0 : ℂ), R z x ∈ U

/-- Holomorphy in every algebraic coefficient, with the specified value. -/
def Regular (R : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∀ x (l : Module.Dual ℂ W), AnalyticAt ℂ (fun z => l (R z x)) 0

/-- The punctured unitary axis through zero. -/
def axis : Filter ℂ := Filter.map (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] (0 : ℝ))

/-- Common-Levi products and adjunction for each test at sufficiently small
nonzero imaginary parameters. Both directions use the same parameter. -/
def AxisLaws (A : InnerProductSpace.Core ℂ V) (B : InnerProductSpace.Core ℂ W)
    (R : ℂ → V →ₗ[ℂ] W) (S : ℂ → W →ₗ[ℂ] V) : Prop :=
  (∀ x, ∀ᶠ z in axis, S z (R z x) = x) ∧ (∀ y, ∀ᶠ z in axis, R z (S z y) = y) ∧
    ∀ x y, ∀ᶠ z in axis, B.inner (R z x) y = A.inner x (S z y)

/-- Analytic extension and two-sided inversion at the central parameter. -/
def SpecializationStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {W : Type v} [AddCommGroup W] [Module ℂ W]
    (A : InnerProductSpace.Core ℂ V) (B : InnerProductSpace.Core ℂ W)
    (R : ℂ → V →ₗ[ℂ] W) (S : ℂ → W →ₗ[ℂ] V),
    MeromorphicFamily R → MeromorphicFamily S → AxisLaws A B R S →
    ∃ e : V ≃ₗ[ℂ] W, Value R e.toLinearMap ∧ Value S e.symm.toLinearMap

end Langlands.Endoscopy.UnitaryGerm
