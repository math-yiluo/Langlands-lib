import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWeightStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative

/-! # Integration by parts along the opposite radical -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module
open scoped _root_.Topology

universe u v b

section

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {U : Subgroup G}
  (c : JacquetCell U) (χ : U →* ℂˣ) {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  (η : Dual ℂ σ.Space) {y : P.ComplexDual} (F : P.normalizedInductionSmooth σ y)

/-- The density with weight evaluated at the section argument. -/
def weightedCell (f : G → ℂ) (n : c.domain) : ℂ :=
  f (n.val⁻¹ * c.long) * integrand c χ η F n

/-- The same density with a derivative at the identity of the translated section. -/
def tangentCell (f : G → ℂ) (X : R.lieAlgebra) (n : c.domain) : ℂ :=
  let g := n.val⁻¹ * c.long
  f g * (η ((indDerivative σ y X (Ind P σ y g⁻¹ F)).val 1) *
    (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹)

end

/-- An opposite radical derivative transfers to the weight, including the
contribution from the character. -/
def JacquetRadicalTransfer : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ), GenericCell B P c χ →
    ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.oppositePair.nilradical →
    ∀ f ∈ R.adCoeffAlgebra, ∃ d ∈ R.adCoeffAlgebra,
      ∀ (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (η : Dual ℂ σ.Space)
        (y : P.ComplexDual) (F : P.normalizedInductionSmooth σ y), σ.IsUnitary →
        Continuous[P.smoothInductionTopology σ y, inferInstance]
          (fun H : P.normalizedInductionSmooth σ y => η (H.val 1)) →
        Integrable (weightedCell c χ η F f) c.μ → Integrable (weightedCell c χ η F d) c.μ →
        Integrable (tangentCell c χ η F f X) c.μ →
        (∫ n, tangentCell c χ η F f X n ∂c.μ) = ∫ n, weightedCell c χ η F d n ∂c.μ

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
