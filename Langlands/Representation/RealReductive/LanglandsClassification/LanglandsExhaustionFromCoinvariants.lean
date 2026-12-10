import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalParabolicCoinvariantStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeInductionSubmodule
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicFrobenius
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof

/-! # Langlands exhaustion from ordinary parabolic coinvariants -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean

open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The extremal coinvariant input and the opposite-induction submodule theorem
imply exhaustion. -/
def LanglandsExhaustionFromCoinvariantsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  ExtremalParabolicCoinvariantStatement.{u, v, w} R →
  LanglandsQuotientExhaustiveStatement.{u, v, w} R

set_option maxHeartbeats 600000 in
theorem langlandsExhaustionFromCoinvariants :
    LanglandsExhaustionFromCoinvariantsStatement.{u, v, w} R := by
  intro hBasic hIntegral hLimit hExtremal hR Y hY hAdmY
  obtain ⟨P, σ, ν, hData, A, hA, hK, hM, hSplit⟩ := hExtremal hR Y hY hAdmY
  let Q := P.opposite
  let S := A.comp (Y.nilradicalPower Q 1).mkQ
  have hS : S ≠ 0 := by
    intro hZero
    apply hA
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (Y.nilradicalPower Q 1) q
    exact LinearMap.congr_fun hZero x
  have hUnitary := isUnitary_of_temperedInducing P σ hData.1
  obtain ⟨_, hAdm⟩ := (hBasic 𝔸 G R Q hR).2.2 σ hUnitary hData.1.1
  have hSCompact (k : Q.zeroLevi.maximalCompact) (x : Y.Space) :
      S (Y.compactAction (Q.zeroLeviCompactMap k) x) =
        harishChandraKAction Q.zeroLevi σ.toFrechet k (S x) := by
    exact hK k (Submodule.Quotient.mk x)
  have hSLevi (Z : Q.zeroLevi.lieAlgebra) (x : Y.Space) :
      S (Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ]
        Q.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra Z) x) =
        harishChandraLieAction Q.zeroLevi σ.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] Z) (S x) := by
    exact hM Z (Submodule.Quotient.mk x)
  have hSSplit (H : Q.splitPart) (x : Y.Space) :
      S (Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Q.splitLieMap H) x) = (ν H + (Q.rho H : ℂ)) • S x := by
    exact hSplit H (Submodule.Quotient.mk x)
  have hSNilradical (Z : R.lieAlgebra) (hZ : (Z : 𝔸) ∈ Q.nilradical) (x : Y.Space) :
      S (Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) = 0 := by
    have hMem := Y.lieAction_mem_nilradicalPower_one Q (Q.one_tmul_mem_complexNilradical hZ) x
    change A (Submodule.Quotient.mk _) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hMem, map_zero]
  obtain ⟨T, hT, hKer, _⟩ :=
    Q.parabolicFrobenius σ ν Y S normalizedInductionSmoothComparison (hAdm ν).1
      hSCompact hSLevi hSSplit hSNilradical
  have hNonzero : T ≠ 0 := by
    intro hZero
    rw [hZero, LinearMap.ker_zero] at hKer
    exact hS (LinearMap.ker_eq_top.mp (top_le_iff.mp hKer))
  have hProper := hT.stableKernel_lt_top hNonzero
  have hInj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rcases hY.2 hT.stableKernel.val hT.stableKernel.prop.1 hT.stableKernel.prop.2 with hBot | hTop
    · exact hBot
    · exact (hProper.ne (Subtype.ext hTop)).elim
  exact ⟨P, σ, ν, hData,
    oppositeInductionSubmodule hBasic normalizedInductionSmoothComparison hIntegral hLimit hR
      P σ ν hData Y hY T hT hInj⟩

end Langlands.RealReductive
