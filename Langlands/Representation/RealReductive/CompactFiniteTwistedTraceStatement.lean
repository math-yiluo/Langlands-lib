import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Integrated twisted trace for a test of finite left translation span -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe v w

/-- On an admissible Hilbert representation, a compactly supported continuous test on `H`
with finite left translation span under `K ≤ H` has an integrated twisted trace for every
bounded linear twist. -/
def CompactFiniteTwistedTraceStatement : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : HilbertRepresentation.{v, w} G) (K H : Subgroup G),
    K ≤ H → IsAdmissibleLC V.action K →
    ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
      [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (f : G → ℂ),
      Continuous (fun h : H => f h) → HasCompactSupport (fun h : H => f h) →
      (Submodule.span ℂ (Set.range fun k : K => fun h : H => f ((k : G)⁻¹ * h))).FG →
      ∀ B : V.Space →L[ℂ] V.Space, ∃ e : ℂ, HasTwistedTraceOn V.action H μ f B e

end Langlands.RealReductive
