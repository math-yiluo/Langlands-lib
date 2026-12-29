import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Rigidity of a continuous density on the Jacquet cell -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module

universe u v b

/-- A Whittaker integral with a weakly continuous density on the cell
has constant density on smooth vectors, with the inducing character law. -/
def JacquetDensityRigidity : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (x : P.ComplexDual)
    (K : c.domain → Dual ℂ σ.Space),
    GenericCell B P c χ →
    (∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, Continuous fun n => K n v) →
    let k := fun (F : P.normalizedInductionSmooth σ x) (n : c.domain) =>
      K n (F.val (n.val⁻¹ * c.long)) * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹
    (∀ F, Integrable (k F) c.μ) →
    (∀ (u : U) F, (∫ n, k (Ind P σ x u F) n ∂c.μ) = (χ u : ℂ) * ∫ n, k F n ∂c.μ) →
    (∀ n : c.domain, ∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, K n v = K 1 v) ∧
    (∀ (m : P.zeroLeviSubgroup) (a : U), (a : G) = c.long * (m : G) * c.long⁻¹ →
      ∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, K 1 (σ.action m v) = (χ a : ℂ) * K 1 v)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
