import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Pseudo-coefficients of discrete series -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open Langlands.Shimura.ClozelRealPlace (IsBiFinite)

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Existence of a pseudo-coefficient (S10.4).** For the real points of a connected reductive
algebraic group, a discrete series modulo `A_G` on which `A_G` acts by `χ⁻¹` has a bi-`K`-finite
test in `C_c^∞(G, χ)` of trace one. Its trace is zero on every inequivalent basic representation
with the same split character. Traces are integrated over `⁰G`. See Clozel–Delorme 1990, §5.2,
Corollary, printed p. 213, and Clozel–Delorme 1985, printed p. 387. -/
def PseudoCoefficientStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsConnectedRealPoints →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (χ : R.splitComponent →* ℂˣ) (δ₀ : HilbertRepresentation.{v, w} G),
    δ₀.IsIrreducible → IsDiscreteSeries R δ₀ μ →
    (∀ (a : R.splitComponent) (x : δ₀.Space),
      δ₀.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
    ∃ f : TestFunction R χ,
      IsBiFinite R.maximalCompact f ∧
      HasTraceOn δ₀.action R.zeroGroup μ f 1 ∧
      ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup)
        (ν : P.ComplexDual), P.IsBasicData δ ν →
        let π := P.normalizedInduction δ ν
        (∀ (a : R.splitComponent) (x : π.Space),
          π.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
        ¬ π.IsEquivalent δ₀ →
        HasTraceOn π.action R.zeroGroup μ f 0

end Langlands.RealReductive
