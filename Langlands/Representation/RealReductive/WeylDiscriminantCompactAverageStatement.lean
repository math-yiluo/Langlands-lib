import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.SphericalFunction

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The right compact average of the inverse square root of the absolute Weyl
discriminant is bounded almost everywhere by a multiple of the spherical function.
Derived from the Cartan-wise estimate of Harish-Chandra, *Two theorems on semi-simple
Lie groups* (1966), Theorem 4 and Lemma 35, printed pp. 109–110, with the extension
to the norm-one group in inner type included in the assertion. -/
def WeylDiscriminantCompactAverageStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  letI : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
  letI : MeasurableSpace R.maximalCompact := borel _
  letI : BorelSpace R.maximalCompact := ⟨rfl⟩
  R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ (x : R.zeroGroup) ∂μ,
      (∫⁻ k : R.maximalCompact,
        (ENNReal.ofReal (Real.sqrt |R.weylDiscriminant ((x : G) * (k : G))|))⁻¹
          ∂HarishChandraSchwartz.normalizedHaar R.maximalCompact) ≤
        ENNReal.ofReal (C * RealReductiveGroup.sphericalXi d (x : G))

end Langlands.RealReductive
