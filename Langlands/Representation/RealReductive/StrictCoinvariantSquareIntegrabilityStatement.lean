import Langlands.Representation.RealReductive.BlattnerModel

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory

/-- Strict inequalities for nilradical coinvariants imply square integrability. -/
def StrictCoinvariantSquareIntegrabilityStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
  ∀ h : IsHarishChandraModuleOf R π.toFrechet ρ d,
    GKModule.HasStrictCoinvariants (R := R)
      { Space := harishChandraSpace R π.toFrechet
        compactAction := ρ
        lieAction := d
        compatible := h.2.2 } →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    IsDiscreteSeries R π μ

end Langlands.RealReductive
