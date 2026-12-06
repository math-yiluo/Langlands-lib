import Langlands.Analysis.ManifoldTestDistribution
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Regular semisimple elements and invariant measures on regular conjugacy classes

This module defines, for a real Lie group `G`, the regular semisimple elements in the sense of
Harish-Chandra, the conjugation-invariant measures carried by a conjugacy class, and the
vanishing of all regular orbital integrals of a smooth compactly supported test.
-/

noncomputable section

open Function MeasureTheory Set
open Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The dimension of the generalized eigenspace for the eigenvalue `1` of the tangent adjoint
operator `Ad(γ)`, the derivative at `1` of `x ↦ γ x γ⁻¹`. -/
def adjointGeneralizedFixedDimension (γ : G) : ℕ :=
  Module.finrank ℝ (Module.End.maxGenEigenspace (groupTangentConjugation I γ).toLinearMap 1)

/-- An element is regular semisimple when its tangent adjoint operator is semisimple and the
generalized eigenspace of `Ad(γ)` for the eigenvalue `1` has the least dimension among all
elements of the group. -/
def IsRegularSemisimple (γ : G) : Prop :=
  Module.End.IsSemisimple (groupTangentConjugation I γ).toLinearMap ∧
    ∀ x : G, adjointGeneralizedFixedDimension I γ ≤ adjointGeneralizedFixedDimension I x

variable [MeasurableSpace G]

/-- A measure on `G` which is finite on compact sets, invariant under every inner
automorphism, and carried by the conjugacy class of `γ`. -/
def IsInvariantOrbitalMeasure (γ : G) (ν : Measure G) : Prop :=
  IsFiniteMeasureOnCompacts ν ∧ (∀ g : G, ν.map (fun x : G => g * x * g⁻¹) = ν) ∧
    ν (range fun x : G => x * γ * x⁻¹)ᶜ = 0

/-- A smooth compactly supported test has vanishing regular orbital integrals when its integral
against every invariant measure carried by a regular semisimple conjugacy class is zero. -/
def HasVanishingRegularOrbitalIntegrals (f : ManifoldTestFunction I G) : Prop :=
  ∀ γ : G, IsRegularSemisimple I γ → ∀ ν : Measure G, IsInvariantOrbitalMeasure γ ν →
    ∫ x, (f : G → ℂ) x ∂ν = 0

end Langlands.Archimedean
