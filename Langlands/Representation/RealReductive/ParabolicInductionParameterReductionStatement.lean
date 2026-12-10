import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonStatement
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-! # The parameter formula for parabolic induction on a given Cartan sum -/

set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieCentralRadical (baseChangeHom)

/-- The parameter formula on a Cartan sum follows from the real zero-Levi
identification and the comparison of Harish-Chandra vectors with smooth sections. -/
def ParabolicInductionParameterReductionStatement : Prop :=
  ZeroLeviLieAlgebraStatement.{u, v} →
  NormalizedInductionSmoothComparisonStatement.{u, v, w} →
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R), R.IsInnerType →
    ∀ (T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra) (H : LieSubalgebra ℝ R.lieAlgebra)
      (e : (P.splitPart × T) ≃ₗ[ℝ] H),
      (∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
        (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)) →
      let TC := (baseChangeHom (K := ℂ) T.incl).range
      let HC := (baseChangeHom (K := ℂ) H.incl).range
      IsSplitCartan HC →
      ∀ (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (Λσ : TC →ₗ[ℂ] ℂ)
        (χσ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
        IsHarishChandraParameter TC Λσ χσ →
        HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi σ.toFrechet χσ →
        ∀ ν : P.ComplexDual, ∃ (Λ : HC →ₗ[ℂ] ℂ) (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
          (∀ (a : P.splitPart) (t : T),
            Λ ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e (a, t))) =
              Λσ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) + ν a) ∧
          IsHarishChandraParameter HC Λ χ ∧
          HasInfinitesimalCharacterOnHarishChandraModule R
            (P.normalizedInduction σ ν).toFrechet χ

end Langlands.RealReductive
