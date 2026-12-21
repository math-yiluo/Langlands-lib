import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntire
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.MinimalParabolicSimpleRoots
import Langlands.Representation.Archimedean.CoverOppositeCoordinates

/-! # Jacquet continuation for discrete series inducing data -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive

universe u v b

/-- In the coordinates before conjugation by the long representative, the
minimal parabolic lies in the opposite parabolic. The character is nontrivial
on the exponential of every simple restricted root space. -/
structure GenericCell {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G}
    (B P : ParabolicPair R) {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ) : Prop where
  minimal : B.IsMinimal
  standard : Nonempty (B.StandardFace P.oppositePair)
  opposite : c.opp = P.coverNbar (MonoidHom.id G)
  compact : c.long ∈ R.maximalCompact
  radical : ∀ g : G, c.long * g * c.long⁻¹ ∈ U ↔ g ∈ B.nilradicalSubgroup
  continuous : Continuous (fun n : U => (χ n : ℂ))
  unitary : ∀ n, ‖(χ n : ℂ)‖ = 1
  generic : ∀ α ∈ B.simpleRestrictedRoots, ∃ X : R.lieAlgebra, (X : 𝔸) ∈ B.rootSpace α ∧
    ∃ n : U, (n : G) = c.long * R.exp X * c.long⁻¹ ∧ χ n ≠ 1

/-- The algebraic extension of the inducing functional is used only through
its restriction to the smooth vectors of the zero Levi. -/
structure SmoothWhittaker {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G}
    {P : ParabolicPair R} {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space) : Prop where
  continuous : IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet
    (ω.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype)
  nonzero : ∃ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ω v ≠ 0
  equivariant : ∀ (m : P.zeroLeviSubgroup) (n : U),
    (n : G) = c.long * (m : G) * c.long⁻¹ →
    ∀ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ω (σ.action m v) = (χ n : ℂ) * ω v

/-- The existence and nonvanishing part of Jacquet continuation for
cuspidal parabolic pairs, in right covariant section conventions. -/
def CuspidalJacquetExistence : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space),
    GenericCell B P c χ → P.IsCuspidal → σ.IsUnitary → P.zeroLevi.IsIrreducibleDiscreteSeries σ →
    SmoothWhittaker c χ σ ω → ∃ Ω, EntireJacquet c χ σ ω Ω ∧ ∀ x, Ω x ≠ 0

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
