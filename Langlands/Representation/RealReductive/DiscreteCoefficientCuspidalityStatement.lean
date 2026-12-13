import Langlands.Representation.RealReductive.CuspidalCartanMoment

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory
open scoped InnerProductSpace

/-- Inverse coefficients of compact-finite vectors in a discrete series are cusp forms. -/
def DiscreteCoefficientCuspidalityStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → IsDiscreteSeries R π μ →
  ∀ x ∈ Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
  ∀ y ∈ Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
    R.IsFullGroupCuspForm (fun g => ⟪x, π.action g⁻¹ y⟫_ℂ)

end Langlands.RealReductive
