import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Finiteness of the discrete series detected by one compact matrix representation.
The representation can be reducible, as when restricting to a Levi subgroup. -/
def DiscreteTypesStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType) (_ : ConnectedSpace R.zeroGroup),
    let S := R.zeroReductive hR
    ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
      (μ : Measure S.zeroGroup), μ.IsHaarMeasure →
    ∀ (𝔱 : LieSubalgebra ℝ S.lieAlgebra), S.IsCompactCartan 𝔱 →
    ∀ (d : ℕ) (τ : S.maximalCompact →* Matrix (Fin d) (Fin d) ℂ),
    let detected := fun (π : HilbertRepresentation.{v,w} R.zeroGroup) =>
      intertwiners π.action S.maximalCompact d τ ≠ ⊥
    {lam | ∃ π, S.IsDiscreteSeriesOfParameter 𝔱 lam μ π ∧ detected π}.Finite ∧
    ∃ D : Set (HilbertRepresentation.{v,w} R.zeroGroup), D.Finite ∧
      (∀ π ∈ D, π.IsIrreducible ∧ IsDiscreteSeries S π μ ∧ detected π) ∧
      ∀ π : HilbertRepresentation.{v,w} R.zeroGroup, π.IsIrreducible → IsDiscreteSeries S π μ → detected π →
        ∃ π' ∈ D, π.IsEquivalent π'

end Langlands.Endoscopy.Archimedean
