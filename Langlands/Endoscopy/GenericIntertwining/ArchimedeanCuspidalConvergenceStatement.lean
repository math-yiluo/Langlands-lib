import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Absolute convergence of Jacquet integrals for discrete series inducing data -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

/-- For a cuspidal parabolic pair and a generic irreducible unitary discrete
series of the zero Levi, the Jacquet integrand of every smooth section is
absolutely integrable at every exponent of a translated positive cone. -/
def CuspidalJacquetConvergence : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space),
    GenericCell B P c χ → P.IsCuspidal → σ.IsUnitary → P.zeroLevi.IsIrreducibleDiscreteSeries σ →
    SmoothWhittaker c χ σ ω →
    ∃ t : ℝ, ∀ x ∈ P.positiveConeTranslate t, ∀ F : P.normalizedInductionSmooth σ x,
      Integrable (integrand c χ ω F) c.μ

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
