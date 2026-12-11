import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # Trace comparison for a scalar multiple of a compact density -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- In an admissible Hilbert representation, if a compactly supported continuous test
acts on the Harish-Chandra space by a scalar multiple of the action of a continuous
density on `K`, its twisted trace has the same scalar factor. -/
def LefschetzDensityTraceComparisonStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G),
    IsAdmissibleLC V.action R.maximalCompact →
    ∀ [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
      (μ : Measure (⊤ : Subgroup G)) [IsFiniteMeasureOnCompacts μ]
      (h f : G → ℂ),
    Continuous (fun k : R.maximalCompact => h k) →
    Continuous f →
    HasCompactSupport f →
    ∀ (I : V.Space →L[ℂ] V.Space) (c e : ℂ),
    HasTwistedTraceOn V.action R.maximalCompact R.maximalCompactHaar h I e →
    (∀ (T : V.Space →L[ℂ] V.Space), HasIntegratedOperator V.action ⊤ μ f T →
      ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
        R.IsDistributionActionValue V.action (R.densityOperator h) x.val y →
        T x.val = c • y) →
    HasTwistedTraceOn V.action ⊤ μ f I (c * e)

end Langlands.RealReductive
