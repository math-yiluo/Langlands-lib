import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetStatement

/-! # A common convergence cone for Whittaker derivatives -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module

universe u v b

/-- The integrals for smooth Whittaker functionals in the derivative span of
one functional converge absolutely on a single translated positive cone. -/
def DerivedJacquetConvergence : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space),
    GenericCell B P c χ → σ.IsUnitary → SmoothWhittaker c χ σ ω →
    ∃ t : ℝ, DerivedJacquetCone c χ σ ω t

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
