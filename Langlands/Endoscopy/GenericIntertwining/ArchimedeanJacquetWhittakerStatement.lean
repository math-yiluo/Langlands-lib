import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Whittaker equivariance of absolutely convergent Jacquet integrals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

/-- For a generic cell and an inducing functional satisfying `SmoothWhittaker`,
at an exponent where the Jacquet integrand of every smooth section is
integrable, left translation of the section by `u` in the Whittaker subgroup
multiplies the Jacquet integral by `χ u`. -/
def JacquetIntegralWhittaker : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)
    (x : P.ComplexDual),
    GenericCell B P c χ → SmoothWhittaker c χ σ ω →
    (∀ F : P.normalizedInductionSmooth σ x, Integrable (integrand c χ ω F) c.μ) →
    ∀ (u : U) (F : P.normalizedInductionSmooth σ x),
      (∫ n, integrand c χ ω (Ind P σ x u F) n ∂c.μ) = (χ u : ℂ) * ∫ n, integrand c χ ω F n ∂c.μ

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
