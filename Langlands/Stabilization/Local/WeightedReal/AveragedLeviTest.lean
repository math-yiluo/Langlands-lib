import Langlands.Representation.RealReductive.InducedCompactPictureLeviTest

/-! # Smooth Levi tests from compact averages in normalized induction -/

noncomputable section

open MeasureTheory Langlands.RealReductive
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- The Levi test obtained by integrating both compact arguments along a
continuous family remains smooth. Its support bound is independent of the
family and coefficients. The formula also gives a single product integral. -/
def AveragedLeviTestStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R) (ν : P.ComplexDual)
    [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μA : Measure P.splitPartSlice) (μN : Measure P.nilradicalSubgroup)
    [μA.IsHaarMeasure] [μN.IsHaarMeasure]
    (χ : R.splitComponent →* ℂˣ) (f : TestFunction R χ) (F : C_c(R.zeroGroup, ℂ)),
    (∀ g : R.zeroGroup, F g = f.val (g : G)) →
    ∃ s : Set P.zeroLeviSubgroup, IsCompact s ∧
    ∀ {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
      [MeasurableSpace Y] [BorelSpace Y] (τ : Measure Y) [IsFiniteMeasure τ]
      (l r : C(Y, R.maximalCompact)) (b : C(Y, ℂ)),
      let g := fun m => ∫ y, b y * P.inducedLeviTest μA μN ν F (l y) (r y) m ∂τ
      tsupport g ⊆ s ∧ (∀ χM, g ∈ TestFunction P.zeroLevi χM) ∧
        ∀ m, g m = ∫ p, b p.1 * P.inducedLeviTestCoefficient ν F (l p.1) (r p.1) m p.2
          ∂τ.prod (μA.prod μN)

end Langlands.Stabilization.Local.WeightedReal
