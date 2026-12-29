import Langlands.Stabilization.Local.WeightedReal.SobolevWeight
import Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeight

/-! # Sobolev estimates from isotypic operator norms -/

noncomputable section

open Langlands Langlands.Analysis Langlands.Analysis.IsotypicBlockTrace
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.RealReductive
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The closed weight with prescribed compact blocks satisfies a Sobolev estimate
for a power of an operator acting by scalars on the blocks exactly when the block
norms satisfy the corresponding power bounds. -/
def BlockSobolevStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G),
    π.IsUnitary → ∀ ha : IsAdmissibleLC π.action R.maximalCompact,
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    let K := R.maximalCompact
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let ρ : Representation ℂ K F := FiniteVectors.representation
      (π.toFrechet.linearRepresentation.comp K.subtype)
    let j := Submodule.inclusion (R.compactFinite_le_smoothVectors π ha)
    ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
      letI := ss
      let I := KFiniteDual.Block ρ
      let p := fun i : I => KFiniteDual.proj i
      ∃ hp : IsBlockFamily ρ p,
        letI := hp.fin
        ∃ ℓ : ∀ i, π.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) ∧
        ∀ M : ∀ i, (p i).range →L[ℂ] (p i).range,
        ∃ (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space),
          IsClosedWeight D W ∧ F ≤ D ∧
          (∀ x y : π.Space, (∃ hx : x ∈ D, W ⟨x, hx⟩ = y) ↔ ∀ i, ℓ i y = M i (ℓ i x)) ∧
          ∀ (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (c : I → ℂ),
            let Z := SmoothVectorManifold.envelopingAction 𝓘(ℝ, R.lieAlgebra) π.action
              (R.expChartEnvelopingEquiv z)
            (∀ i (x : (p i).range), Z (j x.val) = c i • j x.val) →
            ∀ (n : ℕ) (C : ℝ), 0 ≤ C →
              (FiniteSobolevBound R π D W (z ^ n) C ↔ ∀ i, ‖M i‖ ≤ C * ‖c i‖ ^ n)

end Langlands.Stabilization.Local.WeightedReal
