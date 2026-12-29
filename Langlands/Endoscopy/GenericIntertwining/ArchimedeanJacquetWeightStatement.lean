import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement
import Langlands.Representation.RealReductive.AdjointCoefficientAlgebra

/-! # Adjoint coefficient weights in Jacquet integrals -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module

universe u v b

/-- Multiplication by a polynomial in adjoint coefficients preserves
absolute convergence after increasing the depth of the cone. -/
def JacquetWeightIntegrability : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space) (s : ℝ),
    c.opp = P.coverNbar (MonoidHom.id G) →
    (∀ y ∈ P.positiveConeTranslate s, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (integrand c χ ω F) c.μ) →
    ∀ f ∈ R.adCoeffAlgebra, ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r,
      ∀ F : P.normalizedInductionSmooth σ y,
        Integrable (fun n : c.domain => f (n.val⁻¹ * c.long) * integrand c χ ω F n) c.μ

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
