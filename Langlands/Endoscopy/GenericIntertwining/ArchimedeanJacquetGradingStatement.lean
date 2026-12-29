import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentGenerationStatement

/-! # Grading the infinitesimal Whittaker equations of a generic cell -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive

universe u v

/-- A generic cell admits a Jacquet grading whose positive generators span
the transported nilradical and whose functional gives the character there. -/
def JacquetGradingExistence : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ), GenericCell B P c χ →
    ∃ d : JacquetGrading R χ, ∀ Z : R.lieAlgebra, (Z : 𝔸) ∈ B.nilradical →
      R.adjoint c.long Z ∈ Submodule.span ℝ (Set.range d.X) ∧
      ∀ n : U, (n : G) = c.long * R.exp Z * c.long⁻¹ →
        (χ n : ℂ) = Complex.exp (d.ψ (R.adjoint c.long Z))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
