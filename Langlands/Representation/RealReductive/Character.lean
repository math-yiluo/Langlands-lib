import Langlands.Representation.RealReductive.IntegratedOperator
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Ordinary and slice characters of a linear real reductive group -/

noncomputable section

open Function MeasureTheory Set
open Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped Distributions Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Ordinary compactly supported smooth complex functions on `G`. -/
def GlobalTestFunction (R : RealReductiveGroup 𝔸 G) : Submodule ℂ (G → ℂ) where
  carrier := {f |
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f}
  zero_mem' := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    exact ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' {f f'} hf hf' := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨hs, hc⟩ := hf
    obtain ⟨hs', hc'⟩ := hf'
    have hs : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := hs
    have hs' : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f' := hs'
    exact ⟨hs.add hs', hc.add hc'⟩
  smul_mem' c f hf := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨hs, hc⟩ := hf
    have hs : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := hs
    exact ⟨(contDiff_const_smul c).comp_contMDiff hs, hc.mul_left (f := fun _ => c)⟩

/-- The split component acts by the scalar character `χ`. -/
def HasSplitCharacter (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)
    (χ : R.splitComponent →* ℂˣ) : Prop :=
  ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x

variable [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G}

/-- The operator integrated over the whole group is trace class with trace `c`. -/
def HasGlobalTrace (π : HilbertRepresentation G) (μG : Measure G) (f : G → ℂ) (c : ℂ) : Prop :=
  HasTraceOn π.action (⊤ : Subgroup G) (μG.comap Subtype.val) f c

private def globalTraceValue (π : HilbertRepresentation G) (μG : Measure G) (f : G → ℂ) : ℂ := by
  classical
  exact if h : ∃ c, HasGlobalTrace π μG f c then Classical.choose h else 0

/-- The ordinary character on compactly supported smooth functions on `G`.
The value is zero by convention when the trace graph has no value. -/
def character (π : HilbertRepresentation G) (μG : Measure G) (f : GlobalTestFunction R) : ℂ :=
  globalTraceValue π μG f

/-- All ordinary tests have a trace, and the trace functional is a distribution.
Continuity uses pullback and extension by zero from every exponential chart,
with the test-function topology on its open target. -/
def HasGlobalCharacter (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)
    (μG : Measure G) : Prop :=
  μG.IsHaarMeasure ∧
    (∀ f : GlobalTestFunction R, HasGlobalTrace π μG f (character π μG f)) ∧
    (∀ f f' : GlobalTestFunction R, character π μG (f + f') =
      character π μG f + character π μG f') ∧
    (∀ (c : ℂ) (f : GlobalTestFunction R), character π μG (c • f) = c • character π μG f) ∧
    (∀ g : G,
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      Continuous (fun φ : 𝓓(⟨(R.expChart g).target, (R.expChart g).open_target⟩, ℂ) =>
        globalTraceValue π μG ((R.expChart g).source.indicator (fun x => φ (R.expChart g x)))))

/-- The trace value over `⁰G` on a test covariant by `χ`, used on the block
where `A_G` acts by `χ⁻¹` and the slice operator is trace class. -/
def sliceCharacter (π : HilbertRepresentation G) (χ : R.splitComponent →* ℂˣ)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ₀ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ₀] (f : TestFunction R χ) : ℂ :=
  operatorTrace (integratedOperator π μ₀ f)

end Langlands.RealReductive
