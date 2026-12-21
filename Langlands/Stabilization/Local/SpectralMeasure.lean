import Langlands.Stabilization.Local.AffineRational
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.LinearAlgebra.Basis.Defs

/-! # The compact real torus for local spectral inversion -/

noncomputable section
open Classical Complex MeasureTheory
open scoped Real

namespace Langlands.Stabilization.Local.Spectral

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- A real basis that generates the subgroup over the integers exists. -/
def FullLattice (Λ : AddSubgroup V) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ V),
    (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ

/-- Evaluation on all height vectors. -/
def dualValues : (V →ₗ[ℝ] ℝ) →+ (V → ℝ) where
  toFun l := l
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pointwise convergence on the real dual, used with the quotient topology. -/
scoped instance realDualTopology : TopologicalSpace (V →ₗ[ℝ] ℝ) :=
  TopologicalSpace.induced dualValues inferInstance

scoped instance realDualGroup : IsTopologicalAddGroup (V →ₗ[ℝ] ℝ) :=
  isTopologicalAddGroup_induced dualValues

scoped instance torusBorel (Λ : AddSubgroup V) : MeasurableSpace (RealTorus Λ) :=
  borel (RealTorus Λ)

scoped instance torusBorelSpace (Λ : AddSubgroup V) : BorelSpace (RealTorus Λ) := ⟨rfl⟩

/-- The representative formula is independent of the lift by `SpectralMeasureStatement`. -/
def phase {Λ : AddSubgroup V} (x : Λ) (t : RealTorus Λ) : ℂ :=
  exp ((t.out (x : V) : ℝ) * I)

/-- The probability normalization in VIII.1.2 and the monomial integral used in VIII.1.3. -/
def SpectralMeasureStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V), FullLattice Λ →
    CompactSpace (RealTorus Λ) ∧ T2Space (RealTorus Λ) ∧
    (∃! σ : Measure (RealTorus Λ), σ.IsAddHaarMeasure ∧ IsProbabilityMeasure σ) ∧
    (∀ x : Λ, Continuous (phase x) ∧
      (∀ l : V →ₗ[ℝ] ℝ, phase x (QuotientAddGroup.mk l) = exp ((l x : ℝ) * I)) ∧
      (∀ t u : RealTorus Λ, phase x (t + u) = phase x t * phase x u)) ∧
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] (x : Λ),
      (∫ t, phase x t ∂σ) = if x = 0 then 1 else 0

end Langlands.Stabilization.Local.Spectral
