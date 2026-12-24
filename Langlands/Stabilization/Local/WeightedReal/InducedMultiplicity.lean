import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Representation.RealReductive.InductionKTypeTransferStatement

/-! # Uniform compact type multiplicities for normalized induction -/

noncomputable section

open Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- The inducing representation is admissible and its Harish-Chandra module
has finite length, as in the ordinary part of `OmegaRepresentation.AdmissibleFinite`. -/
def IsAdmissibleFinite {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G) : Prop :=
  IsAdmissibleLC π.action R.maximalCompact ∧
    (GKModule.ofRepresentation π.toFrechet (harishChandraKAction R _)
      (harishChandraLieAction R _) (isHarishChandraModuleOf_harishChandra R _)).HasFiniteLength

/-- A single linear bound for the compact type multiplicities of the unitary
inducing representation and all of its normalized inductions, even away from
the imaginary axis. -/
def InducedMultiplicityStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    ∃ n : ℕ, HasKTypeMultiplicityBound P.zeroLevi σ n ∧
      ∀ ν : P.ComplexDual, IsAdmissibleLC (P.normalizedInduction σ ν).action R.maximalCompact ∧
        HasKTypeMultiplicityBound R (P.normalizedInduction σ ν) n

end Langlands.Stabilization.Local.WeightedReal
