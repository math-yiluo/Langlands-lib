import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWordStatement

/-! # Finite expansions by weighted Jacquet integrals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module

universe u v b

/-- The span of families given on sufficiently deep cones by weighted Jacquet
integrals with entire coefficients and zero Levi derivatives. -/
def jacquetExpansions {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G}
    {P : ParabolicPair R} {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} (ω : Dual ℂ σ.Space) :
    Submodule ℂ (∀ y : P.ComplexDual, P.normalizedInductionSmooth σ y → ℂ) :=
  Submodule.span ℂ {T | ∃ (w : List P.zeroLevi.lieAlgebra) (η : Dual ℂ σ.Space)
    (a : P.ComplexDual → ℂ) (f : G → ℂ) (r : ℝ),
    η.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype =
      ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) w) ∧
    Differentiable ℂ a ∧ f ∈ R.adCoeffAlgebra ∧
    ∀ y ∈ P.positiveConeTranslate r, ∀ F : P.normalizedInductionSmooth σ y,
      T y F = a y * ∫ n : c.domain, f (n.val⁻¹ * c.long) * integrand c χ η F n ∂c.μ}

/-- The Lie action on sections preserves finite integral expansions. -/
def JacquetExpansionStability : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space) (s : ℝ),
    GenericCell B P c χ → σ.IsUnitary → SmoothWhittaker c χ σ ω →
    (∀ y ∈ P.positiveConeTranslate s, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (integrand c χ ω F) c.μ) →
    ∀ (T : ∀ y : P.ComplexDual, P.normalizedInductionSmooth σ y → ℂ),
      T ∈ jacquetExpansions c χ ω → ∀ Z : R.lieAlgebra,
      (fun y F => T y (indDerivative σ y Z F)) ∈ jacquetExpansions c χ ω

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
