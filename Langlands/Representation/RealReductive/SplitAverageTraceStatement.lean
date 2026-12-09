import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.InnerType
import Mathlib.MeasureTheory.Measure.Prod

/-! # Split averaging and trace transfer -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.splitComponent]

/-- Average an ordinary test along `A_G` with the inverse character as weight. -/
def splitAverage (χ : R.splitComponent →* ℂˣ) (μA : Measure R.splitComponent)
    (f : GlobalTestFunction R) (g : G) : ℂ :=
  ∫ a : R.splitComponent, f.val ((a : G) * g) * ((χ a)⁻¹ : ℂˣ) ∂μA

/-- Push forward the product measure on `⁰G × A_G` by multiplication. -/
def splitProductMeasure [MeasurableSpace G] [MeasurableSpace R.zeroGroup]
    (μ₀ : Measure R.zeroGroup) (μA : Measure R.splitComponent) : Measure G :=
  Measure.map (fun p : R.zeroGroup × R.splitComponent => (p.1 : G) * (p.2 : G)) (μ₀.prod μA)

universe u v w

/-- In inner type, split averaging is onto the space of covariant tests. For split
action by `χ⁻¹` it transfers traces from the full group with the product Haar measure
to the slice. An arbitrary full-group Haar measure rescales the trace by its ratio
to the product measure. -/
def SplitAverageTraceStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      [MeasurableSpace R.splitComponent] [BorelSpace R.splitComponent]
      (μ₀ : Measure R.zeroGroup) [μ₀.IsHaarMeasure]
      (μA : Measure R.splitComponent) [μA.IsHaarMeasure],
      let μG := splitProductMeasure μ₀ μA
      μG.IsHaarMeasure ∧
      (∀ (χ : R.splitComponent →* ℂˣ), Continuous χ →
        (∀ f : GlobalTestFunction R, splitAverage χ μA f ∈ TestFunction R χ) ∧
        (∀ F : TestFunction R χ, ∃ f : GlobalTestFunction R, splitAverage χ μA f = F.val) ∧
        ∀ (π : HilbertRepresentation.{v, w} G), HasSplitCharacter R π χ⁻¹ →
          ∀ (f : GlobalTestFunction R) (c : ℂ),
            HasGlobalTrace π μG f c ↔
              HasTraceOn π.action R.zeroGroup μ₀ (splitAverage χ μA f) c) ∧
      (∀ (νG : Measure G) [νG.IsHaarMeasure],
        ∃ r : ℝ, 0 < r ∧ νG = ENNReal.ofReal r • μG ∧
          ∀ (χ : R.splitComponent →* ℂˣ), Continuous χ →
            ∀ (π : HilbertRepresentation.{v, w} G), HasSplitCharacter R π χ⁻¹ →
              ∀ (f : GlobalTestFunction R) (c : ℂ),
                HasGlobalTrace π νG f ((r : ℂ) * c) ↔
                  HasTraceOn π.action R.zeroGroup μ₀ (splitAverage χ μA f) c)

end Langlands.RealReductive
