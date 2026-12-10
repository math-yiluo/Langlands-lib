import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.ReflectionLatticeObstruction
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries

/-! # The transformed decomposition of discrete-series induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

section LimitData

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 H) (δ : HilbertRepresentation.{v, w} H)

/-- A nonzero limit constituent on the identity component with nondegenerate
parameters for which the singular coroot computations give lattice
obstructions in the full group. -/
def RealReductiveGroup.HasLimitWithSingularCorootData : Prop :=
  ∃ (V : Submodule ℂ δ.Space) (hV : IsClosed (V : Set δ.Space))
    (hinv : ∀ g ∈ Subgroup.connectedComponentOfOne H, ∀ x ∈ V, δ.action g x ∈ V)
    (𝔥 : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ)
    (Δ : Set (𝔥 →ₗ[ℝ] ℂ)),
    V ≠ ⊥ ∧
    R.identityComponent.IsLimitOfDiscreteSeries 𝔥 lam Δ
      (δ.subrepresentation (Subgroup.connectedComponentOfOne H) V hV hinv) ∧
    R.identityComponent.IsNondegenerateParameter 𝔥 lam Δ ∧
    ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.identityComponent.IsRoot 𝔥 α →
      R.identityComponent.rootPairing 𝔥 lam α = 0 →
        R.identityComponent.HasReflectionLatticeObstruction R 𝔥 α

end LimitData

/-- The Schmid identities and the \(R\)-group count express imaginary
discrete-series induction as a finite orthogonal sum with transformed inducing
data. In a limit branch, the same parameter data carry the singular coroot
computations of Shelstad 1983, §§3.6–3.7. -/
def DiscreteSeriesInductionCayleyDecompositionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (η : P.ComplexDual),
    R.IsConnectedRealPoints → P.IsCuspidal → P.zeroLevi.IsIrreducibleDiscreteSeries σ →
    σ.IsUnitary → (∀ a : P.splitPart, (η a).re = 0) →
    ∃ (n : ℕ) (Q : Fin n → ParabolicPair R)
      (δ : (i : Fin n) → HilbertRepresentation.{v, w} (Q i).zeroLeviSubgroup)
      (ν : (i : Fin n) → (Q i).ComplexDual),
      (P.normalizedInduction σ η).IsUnitary ∧
      (P.normalizedInduction σ η).IsOrthogonalSumOf
        (fun i => (Q i).normalizedInduction (δ i) (ν i)) ∧
      ∀ i, (Q i).IsBasicData (δ i) (ν i) ∧
        (∀ a : (Q i).splitPart, (ν i a).re = 0) ∧
        ((Q i).zeroLevi.IsIrreducibleDiscreteSeries (δ i) ∨
          (Q i).zeroLevi.HasLimitWithSingularCorootData (δ i))

end Langlands.RealReductive
