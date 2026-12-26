import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Holomorphic continuation of Jacquet integrals for minimal parabolic pairs -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

/-- For a minimal parabolic pair with a generic cell, an irreducible unitary
representation `δ` of the zero Levi and an arbitrary linear form `μ` on its
carrier, the Jacquet integrals converge on a translated positive cone and
continue to one family of Whittaker functionals that is weakly holomorphic
along every complex affine line of exponents. -/
def MinimalJacquetContinuation : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (δ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (μ : Module.Dual ℂ δ.Space),
    GenericCell B P c χ → P.IsMinimal → δ.IsUnitary → δ.IsIrreducible →
    ∃ Ω, EntireJacquet c χ δ μ Ω

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
