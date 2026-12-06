import Langlands.Analysis.CechGroupCohomologyBaseChange
import Langlands.Shimura.Unitary.HarrisUnitaryBallCechCover

/-! # Scalar extension in cohomology of compact Harris ball quotients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open CategoryTheory groupCohomology Langlands.Analysis Langlands.Cohomology
open Langlands.QuotientIntegration

/-- Group cohomology of a discrete cocompact subgroup of the Harris unitary group
commutes with characteristic-zero scalar extension and is finite-dimensional for
finite-dimensional coefficients. -/
def HarrisBallGroupCohomologyBaseChangeStatement : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
    (Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d))
    [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)] (A : Rep K Δ) (q : ℕ),
    Function.Bijective
        (groupCohomologyScalarComparison ((repExtendScalarsUnit K L Δ).app A) q) ∧
      (Module.Finite K A → Module.Finite K (groupCohomology A q))

theorem harrisBallGroupCohomologyBaseChange : HarrisBallGroupCohomologyBaseChangeStatement := by
  intro K L _ _ _ _ r I _ _ d Δ _ _ A q
  obtain ⟨τ, hτ₀, hτ₁, hcov⟩ := exists_harrisBall_radius Δ
  have hunion : Convex ℝ (⋃ γ, harrisBallCechCover Δ τ γ) := by
    rw [iUnion_harrisBallCechCover Δ hτ₁.le hcov]
    exact convex_harrisNegativeBallSet r
  have hU := isCechTranslationInvariant_harrisBallCechCover Δ hτ₁.le
  have hne := nonempty_harrisBallCechCover_one Δ hτ₀
  have hfin := finite_harrisBallCechCover Δ hτ₁
  have hopen := isOpen_harrisBallCechCover Δ τ
  have hconv := convex_harrisBallCechCover Δ hτ₁.le
  refine ⟨cechGroupCohomologyBaseChange K L Δ hU hne hfin hopen hconv hunion A q, fun hA => ?_⟩
  let : Module ℚ A := Module.compHom A (algebraMap ℚ K)
  have hex := convexCoverCechExact_rat hopen hconv hunion A
  exact finite_groupCohomology_of_cechCover hU K A.ρ hne hfin hex.1 hex.2 q

end Langlands.Shimura
