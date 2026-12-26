import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Smooth induced sections supported in the open cell -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

/-- For a generic cell there is one continuous compactly supported function `φ`
on the Jacquet domain with `∫ φ χ⁻¹ = 1` such that, at every exponent and for
every smooth vector `v` of the inducing representation, some smooth induced
section takes the value `φ(n) • v` at `n⁻¹ * c.long` for every `n` in the
domain. -/
def OpenCellJacquetSections : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup),
    GenericCell B P c χ →
    ∃ φ : c.domain → ℂ, Continuous φ ∧ HasCompactSupport φ ∧
      (∫ n, φ n * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹ ∂c.μ) = 1 ∧
      ∀ x : P.ComplexDual, ∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet,
        ∃ F : P.normalizedInductionSmooth σ x, ∀ n : c.domain,
          F.val (n.val⁻¹ * c.long) = φ n • v

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
