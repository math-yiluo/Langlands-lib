import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanTensorWeights
import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Finiteness of the discrete series detected by a finite set of compact highest weights,
allowing the positive system to vary with the parameter. -/
def DiscreteCompactStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType) (_ : ConnectedSpace R.zeroGroup),
    let S := R.zeroReductive hR
    ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
      (μ : Measure S.zeroGroup), μ.IsHaarMeasure →
    ∀ (𝔱 : LieSubalgebra ℝ S.lieAlgebra), S.IsCompactCartan 𝔱 →
    ∀ F : Set (𝔱 →ₗ[ℝ] ℂ), F.Finite →
    let occurs := fun (lam : 𝔱 →ₗ[ℝ] ℂ) (π : HilbertRepresentation.{v,w} R.zeroGroup) =>
      S.IsDiscreteSeriesOfParameter 𝔱 lam μ π ∧
      ∃ (ρ : Representation ℂ S.maximalCompact (harishChandraSpace S π.toFrechet))
        (dπ : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S π.toFrechet)),
        IsHarishChandraModuleOf S π.toFrechet ρ dπ ∧
        ∃ ν ∈ F, S.compactCartanHighestWeightSpace
          (S.compactPositiveRoots (S.positiveRootsOfForm 𝔱 lam)) dπ ν ≠ ⊥
    {lam | ∃ π, occurs lam π}.Finite ∧
    ∃ D : Set (HilbertRepresentation.{v,w} R.zeroGroup), D.Finite ∧
      (∀ π ∈ D, ∃ lam, occurs lam π) ∧
      ∀ lam π, occurs lam π → ∃ π' ∈ D, π.IsEquivalent π'

end Langlands.Endoscopy.Archimedean
