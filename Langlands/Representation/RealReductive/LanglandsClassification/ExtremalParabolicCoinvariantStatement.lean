import Langlands.Representation.RealReductive.LanglandsClassification.Data
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariants
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Extremal parabolic coinvariants with tempered Levi quotients -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A nonzero map on ordinary coinvariants with the zero Levi covariance
and normalized split character required for Frobenius reciprocity. -/
def ParabolicPair.HasParabolicCoinvariantMap (Q : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (ν : Q.ComplexDual)
    (Y : GKModule.{u, v, w'} R) : Prop :=
  ∃ A : (Y.Space ⧸ Y.nilradicalPower Q 1) →ₗ[ℂ] harishChandraSpace Q.zeroLevi σ.toFrechet,
    A ≠ 0 ∧
    (∀ (k : Q.zeroLevi.maximalCompact) q,
      A (Y.nilradicalQuotientCompactLevi Q ⟨Q.zeroLeviCompactMap k, k.val.prop⟩ q) =
        harishChandraKAction Q.zeroLevi σ.toFrechet k (A q)) ∧
    (∀ (Z : Q.zeroLevi.lieAlgebra) q,
      A (Y.nilradicalQuotientLevi Q ((1 : ℂ) ⊗ₜ[ℝ]
        Q.zeroLeviToLevi Langlands.RealReductive.zeroLeviLieAlgebra Z) q) =
        harishChandraLieAction Q.zeroLevi σ.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] Z) (A q)) ∧
    (∀ (H : Q.splitPart) q,
      A (Y.nilradicalQuotientSplit Q H q) = (ν H + (Q.rho H : ℂ)) • A q)

/-- Existence of a covariant map from ordinary opposite coinvariants with Langlands data. -/
def ExtremalParabolicCoinvariantStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ Y : GKModule.{u, v, max v w} R, Y.IsIrreducible → Y.IsAdmissible →
    ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      IsLanglandsData P σ ν ∧ P.opposite.HasParabolicCoinvariantMap σ ν Y

end Langlands.RealReductive
