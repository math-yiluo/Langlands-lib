import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement
import Langlands.Analysis.DistributionSymbolSupport

/-! # Whittaker distributions supported on nilradical intersections -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup TopologicalSpace
open scoped Distributions

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- A distribution in the units, in coordinates before translation by the long
representative, vanishes if it transforms by the generic character on the left,
is invariant by the inducing radical on the right and is supported on group
elements with nonzero nilradical intersection. -/
def BruhatDistributionVanishing : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ), GenericCell B P c χ → P.IsMinimal →
    ∀ {Ω : Opens 𝔸}, (Ω : Set 𝔸) = Set.range (Units.val : 𝔸ˣ → 𝔸) →
    ∀ T : 𝓓(Ω, ℂ) →L[ℂ] ℂ,
      (∀ (m : G) (n : U), (n : G) = c.long * m * c.long⁻¹ → ∀ a b : 𝓓(Ω, ℂ),
        (∀ x, b x = a ((R.toUnits m⁻¹ : 𝔸) * x)) → T b = (χ n : ℂ) * T a) →
      (∀ m ∈ P.nilradicalSubgroup, ∀ a b : 𝓓(Ω, ℂ),
        (∀ x, b x = a (x * (R.toUnits m : 𝔸))) → T b = T a) →
      (∀ x ∈ Ω, x ∈ Distribution.dsupport T → ∃ g : G, (R.toUnits g : 𝔸) = x ∧
        ∃ X : 𝔸, X ∈ B.nilradical ∧ R.ad g⁻¹ X ∈ P.nilradical ∧ X ≠ 0) → T = 0

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
